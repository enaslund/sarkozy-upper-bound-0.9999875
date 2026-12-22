#!/usr/bin/env python3
"""Exact dictionary and rational matrix gates for the 39-trace all-cut law."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from hashlib import sha256
from collections import Counter
import argparse, json
import check_coherent_51_chambers as base

HERE = Path(__file__).resolve().parent


def layer(s):
    return (frozenset(v//2 for v in s if v % 2 == 0),
            frozenset(v//2 for v in s if v % 2 == 1))


def matrix_gate(selected, layer_cut):
    n = 63
    c = [[F(0) for _ in range(n)] for _ in range(n)]
    split = layer if layer_cut else base.halves
    for s, value in selected.items():
        a, b = split(s)
        c[base.INDEX[tuple(sorted(a))]][base.INDEX[tuple(sorted(b))]] += value
    assert c == [list(row) for row in zip(*c)]
    edges = {(v, 2*((v//2+(2 if v//2 % 2 == 0 else -2)) % 6)+ell)
             for v in range(12) for ell in range(2)}
    plus = list(range(0, 12, 2)) if layer_cut else list(range(6))
    reflect = (lambda v: v ^ 1) if layer_cut else (lambda v: 2*(5-v//2)+v % 2)
    d = [[int((i, reflect(j)) in edges)-int((reflect(j), i) in edges)
          for j in plus] for i in plus]
    re = [[F(0) for _ in range(n)] for _ in range(n)]
    im = [[F(0) for _ in range(n)] for _ in range(n)]
    for i, j in product(range(6), repeat=2):
        im[i][j] = F(d[i][j])
    for s in base.SUPPORTS[6:]:
        for j in range(6):
            val = 1
            for i in s:
                val *= d[i][j]
            re[base.INDEX[s]][j] = re[j][base.INDEX[s]] = F(val)
    active = [i for i in range(n) if any(re[i]) or any(im[i]) or any(c[i])]
    strength = F(12000, 5021)
    cap = F(219, 100) if layer_cut else F(5413, 1000)
    a = [[re[i][j]+strength*c[i][j]+cap*int(i == j) for j in active] for i in active]
    imag = [[im[i][j] for j in active] for i in active]
    gate = [a[i]+[-x for x in imag[i]] for i in range(len(active))]
    gate += [imag[i]+a[i] for i in range(len(active))]
    report = dict(negative_cap=str(cap), leading_gate=base.psd(gate))
    if layer_cut:
        ix = [i for i in active if any(c[i])]
        report["mean_gate"] = base.psd(
            [[c[i][j]+F(21, 100)*int(i == j) for j in ix] for i in ix])
        assert strength*F(21, 100) < 1 < cap
        report["invariant_cap_below"] = 1
    else:
        core = [i for i in active if set(base.SUPPORTS[i]) <= base.CORE and any(c[i])]
        mixed = [i for i in active if any(c[i]) and i not in core]
        assert all(not c[i][j] for i in core for j in mixed)
        report["core_mean_gate"] = base.psd(
            [[c[i][j]+F(7, 100)*int(i == j) for j in core] for i in core])
        report["mixed_mean_gate"] = base.psd(
            [[c[i][j]+F(21, 100)*int(i == j) for j in mixed] for i in mixed])
        assert strength*(F(16)*F(7, 100)+F(21, 100)) < F(16, 5) < cap
        report["invariant_cap_below"] = "16/5"
    return report


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path, required=True)
    args = ap.parse_args()
    selected = {s: c for s, c in base.dictionary().items()
                if min(map(len, layer(s))) >= 3}
    assert len(selected) == 39
    assert Counter(map(len, selected)) == {6: 12, 7: 24, 8: 3}
    for g in base.GROUP:
        assert {tuple(sorted(g[v] for v in s)): c for s, c in selected.items()} == selected
    assert {tuple(sorted(v ^ 1 for v in s)): c for s, c in selected.items()} == selected
    # Independent within-base flips are deliberately NOT asserted.
    sigma = sum(c*c for c in selected.values())
    eta, t = F(1, 100), F(12, 5)
    assert sigma == F(13, 75)
    assert 2*t/(1+eta+t*t*sigma) == F(12000, 5021)
    ca, cb = {0, 2, 4}, {1, 3, 5}
    chamber_counts, layer_counts = Counter(), Counter()
    for s, u in product(selected, repeat=2):
        a, b = base.halves(s); d, e = base.halves(u)
        if base.good(a & base.CORE, d & base.CORE) and base.good(b & base.CORE, e & base.CORE):
            chamber_counts["core_output_grams"] += 1
        else:
            assert base.good(a & base.PRIVATE, d & base.PRIVATE) and base.good(b & base.PRIVATE, e & base.PRIVATE)
            chamber_counts["private_input_grams"] += 1
        a, b = layer(s); d, e = layer(u)
        assert all(1 <= len(x & ca) <= 2 and 1 <= len(x & cb) <= 2
                   and len(x) >= 3 for x in (a, b, d, e))
        if base.good(a & ca, d & ca) and base.good(b & cb, e & cb):
            layer_counts["A_output_B_input_grams"] += 1
        else:
            assert base.good(b & ca, e & ca) and base.good(a & cb, d & cb)
            layer_counts["A_input_B_output_grams"] += 1
    assert sum(chamber_counts.values()) == sum(layer_counts.values()) == 39**2
    result = dict(status="PASS_EXACT_39_COHERENT_ALL_CUT_GATES",
        scope="Asymptotic chamber/layer matrices and exact covariance geometry; finite prices and native compatibility are separate.",
        parameter=str(t), positive_floor=str(eta), variance=str(sigma),
        strength="12000/5021", support_count=39,
        symmetry="Chamber D3 and simultaneous layer interchange; independent twin swaps are not imposed.",
        chamber_CS=chamber_counts, layer_CS=layer_counts,
        chamber=matrix_gate(selected, False), layer=matrix_gate(selected, True),
        coefficients=[dict(support=list(s), coefficient=str(c)) for s, c in sorted(selected.items())])
    paths = [Path(__file__), HERE/"check_coherent_51_chambers.py",
             HERE/"COHERENT_51_CHAMBERS.md", HERE/"COHERENT_39_ALL_CUTS.md"]
    result["source_sha256"] = {str(p.relative_to(HERE.parents[2])): sha256(p.read_bytes()).hexdigest()
                              for p in paths if p.exists()}
    args.output.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({k: v for k, v in result.items() if k not in ("coefficients", "source_sha256")}))


if __name__ == "__main__":
    main()
