#!/usr/bin/env python3
"""Verify Certificate 27.9 for LL20 and LL22 with outward rounding."""
import argparse
import csv
from fractions import Fraction
import json
from math import ceil
import re

from coefficients import Coefficients, graded
from completion import check_completion
from geometry import DATA, HERE, LEAN, Root, lean_list
from interval import iv
from partition import rebuild
from prices import check_prices
from spectral import Coincidences, Frame, star


CERTIFICATE = HERE.parents[1] / "paper/sections/25_upper_reference.tex"


def rounded(x, scale):
    return Fraction(ceil(Fraction(x.hi) * scale), scale)


def root_bounds(p, length, r, m, z, nstar, collision, soft, frame):
    denominator = 1 - 2 * z - nstar - collision
    assert denominator.gt(0)
    g = (frame + (nstar + collision + m**2 + z**2 + soft) / r) / denominator
    grid_g = rounded(g, 10**8)
    assert (grid_g * r).lt(Fraction(1, 1000))
    rho = (m + nstar + collision) / denominator
    b = p * rho**2 / (1 - grid_g * r)
    d = rounded(grid_g * (b * length / (p * iv(p).ln())).exp(), 10**6)
    return grid_g, b, d


def paper_orders():
    tex = CERTIFICATE.read_text()
    body = tex.split("Read each row below", 1)[1].split(r"\end{tabular}", 1)[0]
    result = {}
    for name, rest in re.findall(r"(LL2[02]) &(.*?)(?=LL2[02] &|\Z)", body, re.S):
        result[name] = [int(k) for seq in re.findall(r"\$([0-9,]+)\$", rest) for k in seq.split(",") if k]
    lean = (LEAN / "UpperCapsPaper/StarPivotCertificate.lean").read_text()
    assert all(order == lean_list(lean, name + "_normOrder") for name, order in result.items())
    return result


def public_ll20_rows(bands):
    text = (LEAN / "UpperCapsPaper/TableData.lean").read_text()
    body = text.split("def rootRows : List CapRow := [", 1)[1].split("]", 1)[0]
    public = []
    for record in re.findall(r"⟨([^⟩]+)⟩", body):
        p, g, b = [Fraction(field.replace(" ", "")) for field in record.split(",")]
        if p < 2**52:
            public.append((p, g, b))
    assert public == [(int(row["X"]), Fraction(row["LL20_g"]), Fraction(row["LL20_B"])) for row in bands]


def check_printed_rows(bands):
    tex = CERTIFICATE.read_text()
    table = tex.split(r"\label{cert:upper-root-caps}", 1)[1].split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
    rows = [re.findall(r"\$([^$]+)\$", line) for line in table.split(r"\\") if line.strip()]
    points = [(r"\Pthree", 167 * 2**40)]
    points.extend((f"2^{{{k}}}", 2**k) for k in range(48, 52))
    points.append((r"\frac{127}{64}2^{51}", 127 * 2**45))
    by_start = {int(row["X"]): row for row in bands}
    assert len(rows) == len(points)
    for cells, (label, p) in zip(rows, points):
        assert cells[0] == label
        record = by_start[p]
        assert len(cells) == 8 and int(cells[1]) == int(record["L"])
        for j, name in ((2, "LL20"), (5, "LL22")):
            mantissa, exp = re.fullmatch(r"([0-9.]+)\\cdot10\^\{(\d+)\}", cells[j + 1]).groups()
            assert Fraction(cells[j]) == Fraction(record[f"{name}_g"])
            assert Fraction(record[f"{name}_B"]) < Fraction(mantissa) * 10**int(exp)
            assert Fraction(cells[j + 2]) == Fraction(record[f"{name}_d"])


def check_printed_example(m_over_r, n_over_r, b, degree_b):
    example = CERTIFICATE.read_text().split(r"For example, at $\Pthree$ on LL20,", 1)[1].split("\n\n", 1)[0]
    intervals = re.findall(r"\$([0-9.]+)<([^<$]+)<([0-9.]+)\$", example)
    assert [term for _, term, _ in intervals] == [r"M_\star/r", r"N_{\rm ns}/r"]
    for value, (lower, _, upper) in zip((m_over_r, n_over_r), intervals):
        assert value.gt(Fraction(lower)) and value.lt(Fraction(upper))
    caps = re.findall(r"\$B_\{\\rm top\}([<>])([0-9.]+)\$", example)
    assert [sign for sign, _ in caps] == ["<", ">"]
    assert b.lt(Fraction(caps[0][1])) and degree_b.gt(Fraction(caps[1][1]))


def check_rows(name, bands, printed_orders, witnesses):
    root = Root(name)
    assert root.norm_order == printed_orders[name]
    coeffs = Coefficients(root)
    frame = Frame(root)
    collision = Coincidences(root)
    norm_groups = root.pivot_groups(root.norm_order)
    mean_groups = root.pivot_groups(root.mean_order)
    anchors = {}
    for b in range(47, 52):
        record = witnesses[str(b)]
        anchors[b] = (frame.check_anchor(2**b, record["schur"]), collision.multiple(record["multiple_orders"]))
    for index, band in enumerate(bands):
        p, length = int(band["X"]), int(band["L"])
        r = 1 / iv(p).sqrt()
        (g_star, alpha, beta, shift), profile = anchors[p.bit_length() - 1]
        ev, aerr, cross, soft = frame.errors(p)
        assert Fraction((1 + ev + shift).hi) <= alpha and Fraction((aerr + cross**2 / shift).hi) <= beta
        dcol = collision.bound(p, profile)
        m, _ = star(norm_groups, root.even, p, r)
        degree_order_m, z = star(mean_groups, root.even, p, r)
        nstar = coeffs.nonstar(p)
        g, b, d = root_bounds(p, length, r, m, z, nstar, dcol, soft, g_star)
        expected = [Fraction(band[f"{name}_{field}"]) for field in ("g", "B", "d", "refined_d")]
        assert [g, rounded(b, 10**6), d] == expected[:3], (name, p, "root cap")
        # The cross-weighted root refinement divides out part of the nonstar normalization, keeping d/g.
        rho = {}
        for t in (0, 8, 10):
            e = graded(t, root.n, p, r)
            rho[t] = (1 + e) / (1 - e)
        divisor = (rho[8]**23 * rho[10]**32 / rho[0]**17 if name == "LL20"
                   else rho[10]**54 / rho[0]**16)
        assert divisor.gt(1)
        new_n = nstar / divisor
        refined_g = (g_star + (new_n + dcol + m**2 + z**2 + soft) / r) / (1 - 2 * z - new_n - dcol)
        refined_d = rounded(refined_g * d / g, 10**6)
        assert refined_d == expected[3], (name, p, "refined block cap")
        if index == 0:
            _, degree_b, _ = root_bounds(p, length, r, degree_order_m, z, nstar, dcol, soft, g_star)
            if name == "LL20":
                check_printed_example(m / r, nstar / r, b, degree_b)
            print(f"{name} first band: M/r={(m/r).mid_str(14)}, N/r={(nstar/r).mid_str(14)}, "
                  f"B_top={b.mid_str(18)}, d={d}, refined d={refined_d}", flush=True)
            print(f"  Using the mean's order for M instead gives B_top={degree_b.mid_str(18)}.", flush=True)
    print(f"{name}: 57 anchor coefficients, 301 root caps and 301 refined block caps verified.", flush=True)


def check_ledger():
    tex = (HERE.parents[1] / "paper/four_routes_ledger.tex").read_text()
    ledger = {name: (direction, Fraction(value)) for name, direction, value in
              re.findall(r"\$([^$]+)\$ & \$([<>])([0-9.]+)\$", tex)}
    def price(name, direction):
        assert ledger[name][0] == direction
        return ledger[name][1]
    positive = Fraction(63, 64) * (price("L_0", "<") + price(r"\mathcal E", "<"))
    positive += price("J", "<") + price("W", "<") + price(r"\mathcal R_u", "<")
    credits = sum(price(k, ">") for k in (r"\Delta_\alpha", r"\Delta_M", r"\Delta_O", r"\Delta_K", r"\Delta_u"))
    theta = positive + (1 - price("m_1", ">")) / 64 - credits
    assert theta < 1
    print(f"Equation (33.5) with the outward entries of Table 13: Theta < {theta} = {iv(theta).mid_str(18)}.")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows-only", action="store_true", help="Use the supplied exact sums and skip tree generation")
    parser.add_argument("--workers", type=int, default=4, help="Number of simultaneous partition shards")
    parser.add_argument("--checker-python", help="Python 3.10+ interpreter for checking the leaf stream (PyPy recommended)")
    args = parser.parse_args()
    with (DATA / "bands.txt").open() as f:
        bands = list(csv.DictReader(f, delimiter=" "))
    assert len(bands) == 301 and int(bands[0]["X"]) == 167 * 2**40
    public_ll20_rows(bands)
    check_printed_rows(bands)
    witnesses = json.loads((DATA / "witnesses.json").read_text())
    orders = paper_orders()
    if args.rows_only:
        print("Row check using the supplied 19-anchor integer sums.", flush=True)
    else:
        rebuild(args.workers, args.checker_python)
    for name in ("LL20", "LL22"):
        check_rows(name, bands, orders, witnesses[name])
    check_completion(bands)
    check_prices()
    from closing import check_closing
    check_closing()
    check_ledger()


if __name__ == "__main__":
    main()
