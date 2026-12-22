#!/usr/bin/env python3
"""Exact geometry and rational spectral gates for the 51-trace chamber law."""
from fractions import Fraction as F
from itertools import combinations, product
from collections import defaultdict, Counter
from pathlib import Path
from hashlib import sha256
import argparse, json

HERE = Path(__file__).resolve().parent
SUPPORTS = [tuple(s) for k in range(1, 7) for s in combinations(range(6), k)]
INDEX = {s: i for i, s in enumerate(SUPPORTS)}
CORE, PRIVATE = {0, 1, 4, 5}, {2, 3}
GROUP = [tuple(2*((shift+sign*(v//2)) % 6)+v % 2 for v in range(12))
         for sign, shift in ((1, 0), (1, 2), (1, 4), (-1, 1), (-1, 3), (-1, 5))]


def halves(s):
    s = tuple(s)
    return (frozenset(v for v in s if v < 6),
            frozenset(2*(5-v//2)+v % 2 for v in s if v >= 6))


def good(s, t):
    return bool(s and t and len(s | t) >= 2)


def self_good(s):
    for g in GROUP:
        a, b = halves(g[v] for v in s)
        if not ((len(a & CORE) >= 2 and len(b & CORE) >= 2) or
                (len(a & PRIVATE) >= 2 and len(b & PRIVATE) >= 2)):
            return False
    return True


def dictionary():
    left, right = (0, 1, 4, 5), (10, 11, 6, 7)
    negative = {0, 1, 10, 11}
    raw = defaultdict(F)
    for k, l in product((3, 4), repeat=2):
        for a, b in product(combinations(left, k), combinations(right, l)):
            support = a+b
            sign = (-1)**len(set(support) & negative)
            for g in GROUP:
                raw[tuple(sorted(g[v] for v in support))] += F(sign, 30)
    assert len(raw) == 75 and all(abs(c) == F(1, 15) for c in raw.values())
    selected = {s: c for s, c in raw.items() if self_good(s)}
    assert len(selected) == 51
    assert sum(c*c for c in selected.values()) == F(17, 75)
    for g in GROUP:
        assert {tuple(sorted(g[v] for v in s)): c for s, c in selected.items()} == selected
    for base in range(6):
        g = list(range(12)); g[2*base], g[2*base+1] = g[2*base+1], g[2*base]
        assert {tuple(sorted(g[v] for v in s)): c for s, c in selected.items()} == selected
    return selected


def psd(matrix):
    a = [row[:] for row in matrix]
    pivots = []
    for k in range(len(a)):
        d = a[k][k]
        assert d > 0, (k, d)
        pivots.append(d)
        for i in range(k+1, len(a)):
            if not a[i][k]:
                continue
            for j in range(i, len(a)):
                a[j][i] -= a[i][k]*a[j][k]/d
                a[i][j] = a[j][i]
    return dict(dimension=len(a), minimum_pivot=str(min(pivots)),
                pivot_sha256=sha256("\n".join(map(str, pivots)).encode()).hexdigest())


def matrices(selected):
    n = len(SUPPORTS)
    c = [[F(0) for _ in range(n)] for _ in range(n)]
    for s, value in selected.items():
        a, b = halves(s)
        c[INDEX[tuple(sorted(a))]][INDEX[tuple(sorted(b))]] += value
    assert c == [list(x) for x in zip(*c)]
    edges = {(v, 2*((v//2+(2 if v//2 % 2 == 0 else -2)) % 6)+layer)
             for v in range(12) for layer in range(2)}
    reflect = lambda v: 2*(5-v//2)+v % 2
    d = [[int((i, reflect(j)) in edges)-int((reflect(j), i) in edges)
          for j in range(6)] for i in range(6)]
    real = [[F(0) for _ in range(n)] for _ in range(n)]
    imag = [[F(0) for _ in range(n)] for _ in range(n)]
    for i, j in product(range(6), repeat=2):
        imag[i][j] = F(d[i][j])
    for s in SUPPORTS[6:]:
        for j in range(6):
            value = 1
            for i in s:
                value *= d[i][j]
            real[INDEX[s]][j] = real[j][INDEX[s]] = F(value)
    active = [i for i in range(n) if any(real[i]) or any(imag[i]) or any(c[i])]
    eta, t = F(1, 100), F(2)
    sigma = F(17, 75)
    strength = 2*t/(1+eta+t*t*sigma)
    assert strength == F(48, 23)
    cap = F(1351, 250)
    a = [[real[i][j]+strength*c[i][j]+cap*int(i == j) for j in active] for i in active]
    im = [[imag[i][j] for j in active] for i in active]
    gate = [a[i]+[-v for v in im[i]] for i in range(len(active))]
    gate += [im[i]+a[i] for i in range(len(active))]
    core = [i for i in active if set(SUPPORTS[i]) <= CORE and len(SUPPORTS[i]) >= 3]
    mixed = [i for i in active if set(SUPPORTS[i]) & CORE and set(SUPPORTS[i]) & PRIVATE
             and any(c[i])]
    assert all(not c[i][j] for i in core for j in mixed)
    assert all(not any(c[i]) or i in core+mixed for i in active)
    cg = [[c[i][j]+F(27, 200)*int(i == j) for j in core] for i in core]
    mg = [[c[i][j]+F(1, 4)*int(i == j) for j in mixed] for i in mixed]
    assert strength*(F(16)*F(27, 200)+F(1, 4)) < F(51, 10) < cap
    assert cap*cap < 30
    return dict(parameter=str(t), positive_floor=str(eta), formal_variance=str(sigma),
                strength=str(strength), negative_cap=str(cap),
                nontrivial_translation_gate=psd(gate),
                core_mean_coefficient_gate=psd(cg),
                mixed_mean_coefficient_gate=psd(mg),
                invariant_cap_strictly_below="51/10",
                active_support_count=len(active), core_mean_arms=len(core),
                mixed_mean_arms=len(mixed))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path, required=True)
    args = ap.parse_args()
    selected = dictionary()
    rows = [(halves(s), c) for s, c in selected.items()]
    counts = Counter()
    for ((a, b), _), ((d, e), _) in product(rows, repeat=2):
        if good(a & CORE, d & CORE) and good(b & CORE, e & CORE):
            counts["core_CS"] += 1
        elif good(a & PRIVATE, d & PRIVATE) and good(b & PRIVATE, e & PRIVATE):
            counts["private_CS"] += 1
        else:
            raise AssertionError((a, b, d, e))
    assert sum(counts.values()) == 51**2
    types = Counter(str(((len(a & CORE), len(a & PRIVATE)),
                         (len(b & CORE), len(b & PRIVATE)))) for (a, b), _ in rows)
    assert all(min(len(a), len(b)) >= 3 for (a, b), _ in rows)
    result = dict(status="PASS_EXACT_51_COHERENT_CHAMBER_GATES",
                  scope="Uniform asymptotic chamber theorem only; no finite remainder, layer price or exponent certificate.",
                  support_count=51, covariance_CS_counts=counts, half_types=types,
                  spectral=matrices(selected),
                  coefficients=[dict(support=list(s), coefficient=str(c))
                                for s, c in sorted(selected.items())])
    paths = [Path(__file__), HERE/"COHERENT_51_CHAMBERS.md",
             HERE/"GENERAL_HALF_STAR_PRODUCTS.md",
             HERE/"COHERENT_HIGHER_STAR_ONE_CUT.md"]
    result["source_sha256"] = {str(p.relative_to(HERE.parents[2])): sha256(p.read_bytes()).hexdigest()
                              for p in paths if p.exists()}
    args.output.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({k: v for k, v in result.items()
                      if k not in ("coefficients", "source_sha256")}))


if __name__ == "__main__":
    main()
