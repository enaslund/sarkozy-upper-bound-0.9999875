#!/usr/bin/env python3
"""Reproduce Certificate 29.4 on both residue classes at the recorded 2^54 anchor."""

from collections import Counter
from fractions import Fraction as F
from math import ceil
from pathlib import Path
import json
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE.parent / "root_caps"))
from interval import iv
from tail_geometry import records
from repair import joint_stars, repair

THRESHOLD = 2**54


def printed_caps():
    source = (ROOT / "lean/Sarkozy/TailPrices/Caps.lean").read_text()
    body = source.split("def tailCapTable", 1)[1].split("/--", 1)[0]
    out = {}
    for u, v, indices, n, d in re.findall(
        r"\(\(true, ⟨\(\.([LDSRC]), \.([LDSRC])\), (.*?)⟩\), (\d+) / (\d+)\)", body
    ):
        fields = iter(re.findall(r"\((\d+) : Fin (\d+)\)", indices))
        name = ""
        for t in (u, v):
            name += dict(L="L", D="F", S="E", R="G", C="C")[t]
            for cardinality in dict(L=(), D=(3,), S=(2,), R=(2, 3), C=(2,))[t]:
                i, m = map(int, next(fields))
                assert m == cardinality and 0 <= i < m
                name += str(i)
        assert next(fields, None) is None and name not in out
        out[name] = F(int(n), int(d))
    assert len(out) == 94
    return out


def tail_weights():
    src = (ROOT / "lean/Sarkozy/PartV/UpperReference.lean").read_text()

    def field(name):
        body = src.split("def " + name + " :", 1)[1].split("\n\n", 1)[0]
        matches = re.findall(r"\| \.([LDSRC]), \.([LDSRC]) => ([0-9 /]+)", body)
        assert len(matches) == 25
        return {a + b: F(v.replace(" ", "")) for a, b, v in matches}

    return field("tailW"), field("tailV")


def replay():
    spectral = json.loads((HERE.parent / "high_roots/data/route_a.json").read_text())["points"]["54"]
    spectra = {}
    for name in ("FF22", "FE22", "EL22", "EE22"):
        row = spectral[name]
        assert {(t["prime_class"], t["sign"]) for t in row["tests"]} == {
            (1, -1),
            (1, 1),
            (3, -1),
            (3, 1),
        }
        spectra[name] = dict(g=F(row["g"]), positive_B=iv(F(row["positive_B"]["hi"])))
    caps = printed_caps()
    w, v = tail_weights()
    repairs, deletion, counts = Counter(), Counter(), Counter()
    seen = set()
    for graph in records():
        name, layers, d = graph["record"], graph["layers"], graph["power"]
        counts[layers] += 1
        if graph["accepted"]:
            continue
        if layers == 2 and d in (2, 3):
            assert name not in seen
            seen.add(name)
            result = repair(graph, THRESHOLD, spectra)
            if d == 2 and graph["kind"] in ("EL", "LE"):
                result = joint_stars(graph, THRESHOLD, result)
            cap = F(ceil(F(result["coefficient"].hi) * 10**9), 10**9)
            assert caps[name] == cap, (name, caps[name], cap)
            repairs[d + 1] += w[graph["state"]] * cap
        else:
            assert d >= 3
            deletion[d] += (w if layers == 2 else v)[graph["state"]]
    assert len(seen) == 94 and seen == set(caps) and counts == {1: 196, 2: 196}
    assert repairs == {3: F(73056854152246473, 12500000000), 4: F(149151332035400049, 68359375)}
    assert deletion == {
        3: F(81606792, 25),
        4: F(50638290432, 5),
        5: F(621170191872, 5),
        6: F(1877429977088, 7),
        7: F(970455252992, 7),
    }
    source = (ROOT / "paper/sections/27_tail_index.tex").read_text()
    for value in (*repairs.values(), deletion[3]):
        assert rf"\tfrac{{{value.numerator}}}{{{value.denominator}}}" in source
    for purpose, a in (
        ("anchor", F(883, 10**6)),
        ("baseline", F(5422587, 6103515625)),
        ("final", F(1814179, 2000000000)),
    ):

        def tail(poly):
            total = iv(0)
            for d, c in poly.items():
                s = F(d, 2) - 2 * a
                assert s > 1
                log_cut = iv(2).ln() * 512
                total += c * ((-s * log_cut).exp() + ((1 - s) * log_cut).exp() / (s - 1))
            return total

        skew = tail(repairs)
        symmetric = skew + tail(deletion)
        assert symmetric.lt(F(1, 10**60)) and skew.lt(F(1, 10**60))
        if purpose == "anchor":
            assert symmetric.lt(F("2.9549e-70")) and skew.lt(F("1.8960e-70"))
        print(f"{purpose} tail S < {symmetric.json(12)['hi']}, A < {skew.json(12)['hi']}")
    print("Verified all 94 printed caps and both tail polynomials on the 392 physical records.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    replay()
