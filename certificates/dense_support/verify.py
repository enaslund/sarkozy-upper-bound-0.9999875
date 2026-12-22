#!/usr/bin/env python3
"""Reconstruct the dense extraction trees and propagate both orientation bounds."""

import argparse
import hashlib
import json
import os
import re
from fractions import Fraction
from itertools import product
from math import ceil
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
SHARED = HERE.parent / "root_caps"
sys.path.append(str(SHARED))
from interval import iv
from physical import geometry
from prices import (
    adjacency,
    check_matrix,
    coarse,
    component,
    frame,
    maximum,
    priced,
    stars,
)


def factors(adj, mask, p):
    n, d = len(adj), max(map(len, adj))
    highest = max(sum((i, j) in mask for i in range(n)) for j in range(n))
    highest = max(highest, max(sum((i, j) in mask for j in range(n)) for i in range(n)))
    r = 1 / iv(p).sqrt()
    eh = coarse(d, n, r)
    assert coarse(d + highest, 2 * n, r).lt(1)
    ratio = iv(1)
    for neighbors in adj:
        e = coarse(len(neighbors), n, r)
        ratio *= (1 + e) / (1 - e)
    table = {}
    for s in range(d + highest + 1):
        table[s] = (1 + coarse(s, n, r) + r * r * 2**s * n * 2**d) / (1 - eh)
        table[80 + s] = (1 + coarse(s, 2 * n, r) + r * r * 2**s * n * 2 ** (2 * d)) / (
            1 - eh
        )
    return r, eh, ratio, table


def generate(work, exe, python, adj, mask, expected):
    n = len(adj)
    graph, order, factor_path, hist, selection, record = (
        work / k
        for k in ("graph", "order", "factors", "histogram", "classes", "checked.json")
    )
    grid = lambda f: "\n".join(
        " ".join(str(int(f(i, j))) for j in range(n)) for i in range(n)
    )
    graph.write_text(
        str(n)
        + "\n"
        + grid(lambda i, j: (i, j) in mask)
        + "\n"
        + grid(lambda i, j: j in adj[i])
        + "\n"
    )
    order.write_text(" ".join(map(str, range(len(mask)))) + "\n")
    r, eh, ratio, table = factors(adj, mask, 2**48)
    dmax = len(table) // 2 - 1
    factor_path.write_text(
        f"{r.hi} {ratio.hi} {eh.hi} {dmax}\n"
        + "".join(f"{table[s].hi} {table[80 + s].hi}\n" for s in range(dmax + 1))
    )
    selection.write_text(" ".join(map(str, range(expected["classes"]))))
    cmd = [exe, graph, order, factor_path, "160", "1", "0", "0", hist, "2000"]
    env = {
        k: v
        for k, v in os.environ.items()
        if k in ("PATH", "LD_LIBRARY_PATH", "TMPDIR")
    }
    env.update(FOURTH_DEPTH="2", FOURTH_FREE_LIMIT="4")
    with (work / "generate.log").open("w") as log:
        with subprocess.Popen(
            cmd, env=env, stderr=log, stdout=subprocess.PIPE
        ) as producer:
            try:
                subprocess.run(
                    [
                        python,
                        "-B",
                        SHARED / "check_shard.py",
                        "--graph",
                        graph,
                        "--order-file",
                        order,
                        "--histogram",
                        hist,
                        "--selection",
                        selection,
                        "--out",
                        record,
                    ],
                    stdin=producer.stdout,
                    check=True,
                )
            finally:
                producer.stdout.close()
            if producer.wait():
                raise RuntimeError((work / "generate.log").read_text()[-2000:])
    checked = json.loads(record.read_text())
    assert (
        checked["classes_total"] == expected["classes"]
        and checked["leaf_total"] == expected["leaves"]
    )
    return hist


def coefficients(hist, adj, mask, p):
    _, eh, ratio, table = factors(adj, mask, p)
    scale = 2**48
    integers = {s: ceil(Fraction(v.sqrt().hi) * scale) for s, v in table.items()}
    total = {(k, b): 0 for k, b in product((2, 3, 4), (0, 1))}
    powers = {}
    for k, ex, mult, count, signature in hist:
        assert (
            mult == 1
            and count > 0
            and sum(n for _, n in signature) == 2 * (len(adj) - k)
        )
        term = count * 2 ** (ex // 2)
        for s, m in signature:
            if (s, m) not in powers:
                powers[s, m] = integers[s] ** m
            term *= powers[s, m]
        total[k, ex % 2] += term
    return [
        (
            (iv(total[k, 0]) + iv(2).sqrt() * total[k, 1])
            / scale ** (2 * (len(adj) - k))
            * ratio**2
            / (1 - eh) ** k
        )
        for k in (2, 3, 4)
    ]


def collision(adj, mask, r):
    n = len(adj)
    d = max(map(len, adj))
    bounds = []
    for pairs in (mask, {(j, i) for i, j in mask}):
        columns = [{j for j in range(n) if (j, i) in pairs} for i in range(n)]
        total = 0
        ratio = iv(1)
        for i, nb in enumerate(columns):
            ratio *= (1 + coarse(len(adj[i]) + len(nb), 2 * n, r)) / (
                1 - coarse(len(adj[i]), n, r)
            )
            for j in range(n):
                merges = sum(j in columns[k] for k in adj[i])
                total += 2 ** (len(nb) - int(j in nb) + merges)
        a = total * r * r
        x = iv(2**d).sqrt() * a
        assert x.lt(1)
        bounds.append(ratio * (a + x * x / (2 * (1 - x / 3))))
    return maximum(bounds)


def check_prices(kind, half, old, components, masks, anchors, witness, printed=None):
    points = (
        [2**47, 167 * 2**40, 2**48, 2**49, 2**50, 2**52, 2**56, 2**60]
        if kind == "LE"
        else [2**47, 2**48]
    )
    adj = adjacency(len(old), half)
    specs = witness["components"]
    component_caps = [tuple(Fraction(s[k]) for k in ("sym", "skew")) for s in specs]
    assert len(specs) == len(components)
    check_matrix(
        [[0] * len(old) for _ in old], [(1, old)], Fraction(2803, 500), Fraction(1, 100)
    )
    assert all(
        old[i][j] == -old[j][i] for i in range(len(old)) for j in range(len(old))
    )
    for mat, (ks, ka) in zip(components, component_caps):
        check_matrix(old, [(1, mat)], ks, ka)
    mixes = []
    for saved in witness.get("mixtures", []):
        weights = list(map(Fraction, saved["weights"]))
        ks, ka = Fraction(saved["sym"]), Fraction(saved["skew"])
        assert (
            len(weights) == len(components) and min(weights) >= 0 and sum(weights) == 1
        )
        check_matrix(old, list(zip(weights, components)), ks, ka)
        mixes.append((weights, ks, ka, saved["prices"]))
    support = {s for mat in [old, *components] for _, _, s in stars(mat)}
    for p in points:
        r = 1 / iv(p).sqrt()
        anchor = 2**47 if p < 2**48 else 2**48
        remainders = [
            sum(c * r**k for k, c in enumerate(co, 2)) + collision(adj, mask, r)
            for co, mask in zip(anchors[anchor], masks)
        ]
        if printed is not None and p in (2**47, 2**48):
            for actual, limit in zip(remainders, printed[p][kind]):
                assert (10**9 * actual).lt(limit)
        parts = []
        for mat, src, (ks, ka) in zip(components, specs, component_caps):
            data = component(
                half,
                old,
                mat,
                remainders,
                dict(src, half_order=witness["half_order"]),
                r,
            )
            error, oldcap, transport, gamma = data
            sym, skew = priced(ks, ka, r, error, oldcap, transport, gamma)
            parts.append((error, oldcap))
        if kind == "EL":
            check_printed(p, sym, skew, witness["prices"][str(p)])
        else:
            gamma = frame(adj, support, r)
            for weights, ks, ka, prices in mixes:
                error = sum(w * t[0] for w, t in zip(weights, parts))
                oldcap = sum(w * t[1] for w, t in zip(weights, parts))
                sym, skew = priced(ks, ka, r, error, oldcap, transport, gamma)
                check_printed(p, sym, skew, prices[str(p)])
        print(
            f"{kind} p={p} old/new remainders {remainders[0].hi:.13E} {remainders[1].hi:.13E}",
            flush=True,
        )


def check_printed(p, sym, skew, prices):
    for val, upper in zip((sym, skew), prices):
        assert ceil(Fraction(val.hi) * 10**12) == Fraction(upper) * 10**12, (
            p,
            val.hi,
            upper,
        )


def manuscript_tables(witnesses):
    paper = HERE.parents[1] / "paper/sections/26_upper_comparison.tex"
    source = paper.read_text()
    start = source.index("10^9" + r"\mathcal R_h(")
    bounds = {}
    for k, row in re.findall(
        r"10\^9\\mathcal R_h\(2\^\{(47|48)\}\)<&([^\n]+)", source[start:]
    ):
        numbers = [Fraction(x) for x in re.findall(r"[0-9]+\.[0-9]+", row)]
        assert len(numbers) == 4
        bounds[2 ** int(k)] = {"LE": numbers[:2], "EL": numbers[2:]}
    assert len(bounds) == 2
    el = re.findall(
        r"\(s_\{\\rm EL\},a_\{\\rm EL\}\)\s*&=\(([0-9.]+),\\,([0-9.]+)\)\s*&&\\text\{at \}2\^\{(47|48)\}",
        source,
    )
    assert len(el) == 2
    for sym, skew, k in el:
        assert [Fraction(sym), Fraction(skew)] == list(
            map(Fraction, witnesses["EL"]["prices"][str(2 ** int(k))])
        )
    start = source.index(r"endpoint & vector & $s_{\rm LE}$")
    lines = source[start:].split(r"\bottomrule", 1)[0]
    le = re.findall(r"\$([^$]+)\$ & (I{1,2}) & \$([0-9.]+)\$ & \$([0-9.]+)\$", lines)
    assert len(le) == 7
    for point, vector, sym, skew in le:
        p = (
            167 * 2**40
            if point == r"167\cdot2^{40}"
            else 2 ** int(re.fullmatch(r"2\^\{(\d+)\}", point).group(1))
        )
        assert (p < 2**52) == (vector == "II")
        saved = witnesses["LE"]["mixtures"][len(vector) - 1]["prices"][str(p)]
        assert list(map(Fraction, saved)) == [Fraction(sym), Fraction(skew)]
    return bounds


def run(work, python):
    exe = work / "dense-trees"
    subprocess.run(
        ["g++", "-O3", "-std=c++17", SHARED / "generate_tree.cpp", "-o", exe],
        check=True,
    )
    witnesses = json.loads((HERE / "witnesses.json").read_text())
    printed = manuscript_tables(witnesses)
    for kind in ("LE", "EL"):
        half, old, components, masks = geometry(kind)
        adj = adjacency(len(old), half)
        anchors = {2**47: [], 2**48: []}
        for label, mask in zip(("old", "new"), masks):
            folder = work / (kind + "_" + label)
            folder.mkdir()
            expected = witnesses[kind]["supports"][label]
            print(f"Checking {kind} {label} on {len(mask)} pairs", flush=True)
            path = generate(folder, exe, python, adj, mask, expected)
            content = path.read_bytes()
            assert hashlib.sha256(content).hexdigest() == expected["histogram_sha256"]
            hist = json.loads(content)["rows"]
            for p, co in anchors.items():
                co.append(coefficients(hist, adj, mask, p))
        check_prices(
            kind, half, old, components, masks, anchors, witnesses[kind], printed
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--checker-python", default=shutil.which("pypy3") or sys.executable
    )
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="sarkozy-dense-prices-") as folder:
        run(Path(folder), args.checker_python)
