"""Coarse root coefficient triples, conditional stars, and coincidence majorants."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import ceil, prod
import json

from physical import largest, smaller, cut, r_of, E, R_full, DATA, iv
from geometry import Root
from spectral import Coincidences, star
from coefficients import SCALE

FLOORS = (52, 54, 56, 58, 60)


@lru_cache(None)
def root_data(name):
    root = Root(name)
    c = cut(name)
    assert root.sig == c["sig"] and root.adj == c["adj"] and root.cross == c["N"]
    n = root.n
    tables = json.loads((DATA / f"{name}_sums.json").read_text())
    assert tuple(tables["bits"]) == FLOORS and len(tables["tables"]) == len(FLOORS)
    factors = list(map(int, (DATA / f"{name}_factors.txt").read_text().split()))
    assert factors[:3] == [len(FLOORS), n, 20] and len(factors) == 4 + len(FLOORS) * 161
    cross = [
        [len(root.adj[i] & root.cross[j]) for j in root.vertices] for i in root.vertices
    ]
    maxima = [
        max(
            sum(
                2 ** (cross[i][j] + (cross[j][i] if cover else 0))
                for j in root.vertices
            )
            for i in root.vertices
        )
        for cover in (False, True)
    ]
    triples = {}
    for idx, bits in enumerate(FLOORS):
        p = 2**bits
        worst = E(max(root.inner_degree), n, p)
        assert worst.lt(1)
        bases = [0] * 160
        for offset, excluded, mx in zip((0, 80), (n, 2 * n), maxima):
            for s in range(21):
                factor = (1 + E(s, excluded, p) + F(2**s * mx, p)) / (1 - worst)
                bases[offset + s] = ceil(F(factor.sqrt().hi) * SCALE)
        assert factors[4 + idx * 161 : 4 + (idx + 1) * 161] == [bits, *bases]
        triple = []
        for k, (even, odd) in enumerate(tables["tables"][idx], 2):
            assert int(even) >= 0 and int(odd) >= 0
            triple.append(
                (int(even) + iv(2).sqrt() * int(odd))
                / SCALE ** (2 * (n - k))
                * R_full(c, p) ** 2
                / (1 - worst) ** k
            )
        assert len(triple) == 3
        triples[bits] = triple
    signed = (
        root.pivot_groups(root.norm_order),
        root.pivot_groups(root.mean_order),
        root.even,
    )
    unsigned = Counter()
    correction = 0
    for support in root.cross:
        correction += 2 ** (len(support) - 1) - 1 if support else 0
        for size in range(3, len(support) + 1):
            unsigned.update(combinations(sorted(support), size))
    root.supports = unsigned
    unsigned = (
        root.pivot_groups(root.norm_order),
        root.pivot_groups(root.mean_order),
        correction,
    )
    return triples, (signed, unsigned), Coincidences(root).single


def terms(name, bits):
    triples, stars, counts = root_data(name)
    q = max(b for b in FLOORS if b <= bits)
    p = 2**bits
    r = r_of(p)
    raw = sum(x * r**k for k, x in enumerate(triples[q], 2))
    marginal = largest(star(norm, even, p, r)[0] for norm, mean, even in stars)
    mean = largest(2 * star(groups, even, p, r)[1] for norm, groups, even in stars)
    return raw, marginal, mean, counts


def collisions(name, p, counts):
    c = cut(name)
    n = c["n"]
    adj = c["adj"]
    cross = c["N"]
    coefficient = sum(
        2 ** (c["r"][i] - int(j in cross[i]) + len(adj[i] & cross[j]))
        for i in range(n)
        for j in range(n)
    )
    simple = iv(coefficient) / p
    x = iv(2 ** max(c["d0"])).sqrt() * simple
    numer = prod(1 + E(d, 2 * n, p) for d in c["dtot"])
    denom = prod(1 - E(d, n, p) for d in c["d0"])
    assert denom.gt(0)
    tail = numer * (x.exp() - 1 - x)
    native = (numer * simple + tail) / denom
    if counts is None:
        return native, native
    assert sum(counts.values()) == coefficient
    powers = {}

    def power(t, h):
        if (t, h) not in powers:
            powers[t, h] = (1 + E(t, 2 * n, p)) ** h
        return powers[t, h]

    ordered = (
        sum(
            cnt * prod(power(t, h) for t, h in profile)
            for profile, cnt in counts.items()
        )
        / p
    )
    return native, smaller(native, (ordered + tail) / denom)
