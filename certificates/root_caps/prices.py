"""Finite upper comparison charges at the final exponent, from the released band data."""

import csv
from fractions import Fraction as F
from math import ceil, isqrt
import re

from completion import completion_records, weights
from geometry import DATA, LEAN
from interval import Iv, iv

FINAL_A = F(1814179, 2000000000)
STATES = "LR RL DD DS SD SS LC CL DR RD SR RS".split()
MULT = dict(L=1, D=3, S=2, R=6, C=2)
DEG = dict(L=0, D=1, S=1, R=2, C=3)
FOLDED = dict(LR=6, RL=2, DD=6, DS=4, SD=6, SS=4)
CAPS = dict(
    DD=("8.873538", "6.087447"),
    DS=("7.193144", "5.748158"),
    SD=("5.997372", "5.173918"),
    SS=("4.832", "4.832"),
    LC=("1.162", "1.0024"),
    CL=("1.8972", "2.0056"),
)
REBATES = dict(LR=("4.2612", "4.0668"), RL=("2.9322", "1.4466"))


def ledger_rows():
    source = (LEAN / "HsumProof/UpperData.lean").read_text()
    rows = {}
    for i, body in re.findall(r"def led(\d+) : List .*? := \[(.*?)\]", source, re.S):
        pairs = [tuple(map(int, entry)) for entry in re.findall(r"\((\d+), (\d+), (\d+), (\d+)\)", body)]
        assert len(pairs) == len(STATES)
        rows[int(i)] = {state: (F(a, b), F(c, d)) for state, (a, b, c, d) in zip(STATES, pairs)}
    assert list(map(int, re.findall(r"led(\d+)", source.split("def ledgerTab", 1)[1]))) == list(
        range(310)
    )
    return rows


def coefficients(w, v, ledger, *, refined):
    # Full deletion polynomial, including the 28 nonaccepting folded records.
    poly = {d: [F(0), F(0)] for d in range(3, 8)}
    poly[3][0] = sum(n * v[k] for k, n in FOLDED.items())
    for u in DEG:
        for t in DEG:
            d, n = DEG[u] + DEG[t], MULT[u] * MULT[t]
            if d >= 4:
                poly[d][0] += n * w[u + t]
            if d + 1 >= 4:
                poly[d + 1][0] += n * v[u + t]
    for state in STATES:
        d = 1 + sum(DEG[t] for t in state)
        for k in (0, 1):
            entry = ledger[state][k]
            if refined and state in CAPS:
                entry = F(CAPS[state][k])
            elif refined and state in REBATES:
                entry -= F(REBATES[state][k])
            assert entry > 0
            poly[d][k] += w[state] * entry
    return poly


def normalizer(w, v, h, y):
    r = F(isqrt(10**200 // y), 10**100)
    original = sum(
        MULT[u] * MULT[t] * (w[u + t] + r * v[u + t]) * r ** (DEG[u] + DEG[t]) for u in DEG for t in DEG
    )
    assert w["LL"] == 1 and 0 < h <= 1
    mass = 1 + h * (original - 1)
    return h * F(ceil(10**30 / mass), 10**30)


def far_runs():
    source = (LEAN / "PaperNumbers/BandData.lean").read_text()
    runs = {}
    for f, body in re.findall(r"def farRuns(\d+)c0 : List .*? := \[(.*?)\]", source, re.S):
        group = [tuple(map(int, entry)) for entry in re.findall(r"\((\d+), (\d+), (\d+)\)", body)]
        assert group and group[0][0] == 0
        assert all(a <= b and n >= 1 for a, b, n in group)
        assert all(a == prev[1] + 1 for prev, (a, _, _) in zip(group, group[1:]))
        assert re.search(rf"def farRuns{f} : [^\n]+ := farRuns{f}c0\s*\n", source)
        runs[int(f) + 301] = group
    assert len(runs) == 9
    return runs


def charges(x, y, budget, runs, exponent):
    """Equation (20.4), using the chord of 1/u on each log cell in its integral."""
    cells = runs[-1][1] + 1 if runs else 2
    u = iv(x).ln()
    step = (iv(y).ln() - u) / cells
    eps = F(2411, 5000000) / u
    density = F(1, 2) + eps
    # z = (s-1) step. Integrate exp(-(s-1)t) times the two affine basis functions.
    chord = {}
    for d in range(3, 8):
        alpha = F(d - 2, 2)
        z = step * alpha
        fade = (-z).exp()
        f = (1 - (1 + z) * fade) / z
        chord[d] = ((1 - fade - f) / alpha, f / alpha)
    inv = 1 / u
    r = 1 / iv(x).sqrt()
    rstep = (-step / 2).exp()
    total = {d: iv(0) for d in chord}
    longest = iv(0)
    previous = iv(0)
    run = 0
    old_n = None
    for j in range(cells):
        upper = u + step
        if runs:
            if j > runs[run][1]:
                run += 1
            n = runs[run][2]
            assert (n * upper).lt(budget)
        else:
            ratio = budget / upper
            n = int(ratio.lo)
            assert n >= 1 and int(ratio.hi) == n
        length = n * upper
        longest = Iv(max(longest.lo, length.lo), max(longest.hi, length.hi))
        if old_n != n:
            price = (2 * exponent * length).exp()
            growth = (2 * exponent * n * step).exp()
        else:
            price *= growth
        g = price / n
        delta = g - previous
        jump = Iv(max(0, delta.lo), max(0, delta.hi))
        inv_next = 1 / upper
        main = density * g
        boundary = 2 * eps * jump * inv
        restart = price * r * r
        power = r
        for d, (left, right) in chord.items():
            total[d] += power * (restart + main * (left * inv + right * inv_next) + boundary)
            power *= r
        r *= rstep
        u, inv, old_n, previous = upper, inv_next, n, g
    return total, longest


def check_baseline_groups(groups, totals, paper_dir):
    text = (paper_dir / "sections/E_data.tex").read_text()
    table = text.split("The upper bands: root entries", 1)[1].split("tail datum &", 1)[0]
    rows = [line for line in table.splitlines() if line.startswith("$[")]
    assert len(rows) == len(groups) == 14
    for row, subtotal in zip(rows, groups):
        cells = re.findall(r"\$([0-9.]+)\\cdot10\^\{(-?\d+)\}\$", row)
        assert len(cells) == 2
        for (digits, exp), price in zip(cells, subtotal):
            unit = F(10) ** (int(exp) - len(digits.split(".")[1]))
            rounded = F(digits) * F(10) ** int(exp)
            assert price.gt(rounded - unit) and price.lt(rounded)
    anchors = (paper_dir / "sections/26_upper_comparison.tex").read_text()
    caps = ["0.013780948065193294", "0.006641335659555205", "0.013866153512", "0.006682351376"]
    for j, (cap, total) in enumerate(zip(caps, totals)):
        # For the two baseline totals include a coarse bound for the separately priced tail.
        assert cap in anchors and (total + (F(1, 10**60) if j >= 2 else 0)).lt(F(cap))
    print("Reproduced 28 Appendix E rounding windows and four pre-refinement price bounds.", flush=True)


def check_prices():
    with (DATA / "bands.txt").open() as f:
        factors = {int(b["X"]): F(b["h"]) for b in csv.DictReader(f, delimiter=" ")}
    records, ledgers, runs = completion_records(), ledger_rows(), far_runs()
    totals = [iv(0), iv(0)]
    baseline = [iv(0) for _ in range(4)]
    groups = []
    anchor = F(883, 10**6)
    historical = F("0.00068688")
    baseline_a = F(5422587, 6103515625)
    last = None
    for i in range(310):
        rec = records[i]
        x, y, budget = map(
            int, re.search(r"start := (\d+)\n  stop := (\d+)\n  budget := (\d+)", rec).groups()
        )
        assert x == (last or 167 * 2**40) and y > x
        if i >= 301:
            assert (x & (x - 1)) == (y & (y - 1)) == 0
            assert runs[i][-1][1] + 1 == 128 * (y.bit_length() - x.bit_length())
        w, v = (weights(rec, k) for k in ("w", "v"))
        h = factors[x] if i < 301 else F(1)
        scale = normalizer(w, v, h, y)
        poly = coefficients(w, v, ledgers[i], refined=True)
        charge, _ = charges(x, y, budget, runs.get(i), FINAL_A)
        old = coefficients(w, v, ledgers[i], refined=False)
        first_a = historical if i >= 301 else anchor
        unit, length = charges(x, y, budget, runs.get(i), first_a)
        to_anchor = (2 * (anchor - first_a) * length).exp()
        to_base = (2 * (baseline_a - first_a) * length).exp()
        if i == 0 or x & (x - 1) == 0:
            groups.append([iv(0), iv(0)])
        for k in (0, 1):
            old_sum = sum((old[d][k] * q for d, q in unit.items()), iv(0))
            groups[-1][k] += old_sum * to_anchor
            baseline[k] += old_sum * to_anchor
            baseline[k + 2] += old_sum * to_base
            totals[k] += sum((poly[d][k] * q for d, q in charge.items()), iv(0)) * scale
        last = y
    assert last == 2**512
    print("Direct finite upper prices, all 310 bands:", *(x.json(30) for x in totals), flush=True)
    # Bind the outward upper bounds and the actual common allowances to the paper.
    paper_dir = LEAN.parents[1] / "paper"
    check_baseline_groups(groups, baseline, paper_dir)
    paper = (paper_dir / "sections/32_four_routes_closing.tex").read_text()
    macros = (paper_dir / "four_routes_values.tex").read_text()
    exponent = re.search(r"\\newcommand\{\\FourRoutesA\}\{\\frac\{(\d+)\}\{(\d+)\}\}", macros)
    assert exponent and FINAL_A == F(*map(int, exponent.groups()))
    formal = (LEAN / "MainFinal/FinalUpperAssignments.lean").read_text()
    reported = re.search(r"sums are less than \$([0-9.]+)\$ and\s+\$([0-9.]+)\$", paper)
    assigned = re.search(r"S_u=([0-9.]+),\\qquad A_u=([0-9.]+)", paper)
    assert reported and assigned
    for k, (actual, bound, allowance) in enumerate(zip(totals, reported.groups(), assigned.groups())):
        allowance = allowance.rstrip(".")
        label = ("finalUpperSym", "finalUpperSkew")[k]
        assert f"def {label} : ℝ := {allowance}\n" in formal
        assert actual.lt(F(bound)) and F(bound) < F(allowance)
    return totals


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_prices()
