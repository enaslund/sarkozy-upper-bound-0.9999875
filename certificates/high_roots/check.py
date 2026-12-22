#!/usr/bin/env python3
"""Check the operative Route A spectral endpoints, including class one at the extreme tail."""

import argparse
import json
from fractions import Fraction as F
from math import ceil
from physical import DATA, r_of
from fields import components
from model import embed, positive_definite
from root_terms import root_data

from selection import ROOTS, NONROOT, MID54, HIGH, trace


def up(x, scale):
    return F(ceil(F(x.hi) * scale), scale)


def gate(name, bits, rec):
    classes = (3,) if bits in (47, 48) else (1, 3)
    tests = rec["tests"]
    assert sorted((t["prime_class"], t["sign"]) for t in tests) == [
        (c, s) for c in classes for s in (-1, 1)
    ]
    co = components(name, bits, classes)
    cp, ep = (up(co[k], 10**10) for k in ("cperp", "epsV"))
    assert ep < 1
    rr = r_of(2**bits)
    gg = []
    for t in tests:
        mod = t["prime_class"]
        sign = t["sign"]
        tau = F(t["tau"])
        assert tau > 0
        eq, eb = up(co["etaQ"][mod], 10**10), up(co["etaB"][mod], 10**10)
        mt = co["mats"][mod]
        d, h, dd = (mt[k] for k in ("DE", "Hplus", "DD"))
        n = len(d)
        diag = cp + tau - eq - eb / tau
        real = [
            [
                (diag if i == j else 0)
                + F(dd[i][j] - h[i][j]) / tau
                + (sign * d[i][j] if mod == 1 else 0)
                for j in range(n)
            ]
            for i in range(n)
        ]
        matrix = (
            real if mod == 1 else embed(real, [[sign * x for x in row] for row in d])
        )
        positive_definite(matrix)
        g = F(ceil((cp + tau) / (1 - ep) * 10**8) + 1, 10**8)
        assert g == F(t["g"]), (name, bits, "sign cap", g, F(t["g"]))
        gg.append((g, mod))
    g = max(t[0] for t in gg)
    assert g == F(rec["g"]) and (g * rr).lt(1)
    if bits == 64:
        winners = {m for z, m in gg if z == g}
        assert winners == ({1, 3} if name in ("FE22", "EE22") else {1})
    positive = (2**bits) * co["eps_rho"] ** 2 / (1 - g * rr)
    assert F(positive.hi) <= F(rec["positive_B"]["hi"]), (
        name,
        bits,
        "positive B",
        positive,
        rec["positive_B"],
    )
    return len(tests)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cut", choices=ROOTS + NONROOT)
    parser.add_argument("--bits", type=int, choices=(47, 48) + HIGH)
    args = parser.parse_args()
    pts = json.loads((DATA / "route_a.json").read_text())["points"]
    assert set(map(int, pts)) == {47, 48, *HIGH}
    checks = 0
    for key, point in pts.items():
        bits = int(key)
        expected = set(NONROOT if bits in (47, 48) else ROOTS)
        if bits == 64:
            expected.update(NONROOT)
        if bits == 54:
            expected.update(MID54)
        assert set(point) == expected
        for name, rec in point.items():
            if (args.cut and name != args.cut) or (args.bits and bits != args.bits):
                continue
            n = gate(name, bits, rec)
            checks += n
            print(
                f"{name} at 2^{bits} passed {n} spectral tests and the positive endpoint bound.",
                flush=True,
            )
    assert checks > 0
    if args.bits is None and args.cut is None:
        assert checks == 168
        trace(pts)
        val = sum(
            v * F(1, 2 ** (27 * k)) for k, v in enumerate(root_data("LL22")[0][54])
        )
        assert val.lt(11440880382)
        print(f"LL22 at 2^54 has C2 + 2^-27 C3 + 2^-54 C4 < {ceil(val.hi):,}.")
        print(f"Passed {checks} rational spectral tests.")


if __name__ == "__main__":
    main()
