"""Bind the fixed Route A endpoints to the 310 completion records and the separate all-prime tail."""

from fractions import Fraction as F
from math import ceil
import re
from physical import iv
from observed import observed_caps
from completion import completion_records, parameters, weights, LEAN

HIGH = (52, 53, 54, 55, 56, 57, 58, 60, 64)
ROOTS = ("LL20", "LL22")
NONROOT = (
    "LL10",
    "FL21",
    "EL21",
    "FL22",
    "EL22",
    "FF22",
    "FE22",
    "EE22",
    "FL11",
    "EL11",
)
MID54 = ("EL22", "FF22", "FE22", "EE22")
BUDGET = F(50000, 27)
LAYER = {
    "LL": "LL22",
    "LF": "FL22",
    "LE": "EL22",
    "FF": "FF22",
    "FE": "FE22",
    "EE": "EE22",
}
PAIR = {frozenset(pair): name for pair, name in LAYER.items()}
FIELD = dict(zip("LDSRC", "LFEEE"))


def inflate(record, p, budget):
    g = F(record["g"])
    B = F(record["positive_B"]["hi"])
    return g * (iv(B) * budget / (p * iv(p).ln())).exp()


def trace(points):
    records = completion_records()
    observed = {
        str(bits): observed_caps(bits, points[str(bits)]["EL22"]) for bits in (47, 48)
    }
    high = []
    for i in range(310):
        record = records[i]
        p, stop, length = map(
            int,
            re.search(
                r"start := (\d+)\n  stop := (\d+)\n  budget := (\d+)", record
            ).groups(),
        )
        assert 2**47 <= p < stop <= 2**512 and 0 < length <= BUDGET
        base, reserve = (parameters(record, k) for k in ("ord", "res"))
        cap = weights(record, "cap")
        floor = "47" if p < 2**48 else "48"
        point = points[floor] | observed[floor]
        d = {
            name: F(ceil(F(inflate(row, p, length).hi) * 10**6), 10**6)
            for name, row in point.items()
        }
        for field, chamber in zip("LFE", ("LL10", "FL11", "EL11")):
            assert d[chamber] <= reserve[field][0] and d[chamber] <= base[field][0]
        for field, chamber in [("F", "FL21"), ("E", "EL21")]:
            assert d[chamber] <= base[field][0]
        assert set(cap) == {a + b for a in FIELD for b in FIELD}
        for (a, b), v in cap.items():
            if a + b == "LL":
                continue
            if a + b in ("LR", "RL"):
                name = "G"
            elif a + b in ("LC", "CL"):
                name = "C"
            else:
                name = PAIR[frozenset([FIELD[a], FIELD[b]])]
            assert d[name] <= v, (i, a, b, d[name], v)
        if p >= 2**52:
            bits = p.bit_length() - 1
            assert p == 2**bits and bits in HIGH
            row = []
            for nm, recorded in zip(ROOTS, (base["L"][0], cap["LL"])):
                entry = points[str(bits)][nm]
                dh = inflate(entry, p, BUDGET)
                assert ceil(dh.hi) == recorded and dh.lt(F(entry["g"]) + F(12, 10**6))
                row.append((F(entry["g"]), int(recorded)))
            high.append((bits, row))
    assert [b for b, _ in high] == list(HIGH)
    src = (LEAN.parents[1] / "paper/sections/25_upper_reference.tex").read_text()
    cert = src.split(r"\label{cert:upper-completed-root}", 1)[1].split(
        r"\end{certificate}", 1
    )[0]
    table = re.findall(
        r"\$2\^\{(\d+)\}\$ & \$([\d.]+)\$ & \$(\d+)\$ & \$([\d.]+)\$ & \$(\d+)\$", cert
    )
    assert [
        (int(b), [(F(g), int(d)), (F(g2), int(d2))]) for b, g, d, g2, d2 in table
    ] == high
    tail = (LEAN / "PartV/UpperReference.lean").read_text()

    def declaration(name):
        return tail.split("def " + name + " :", 1)[1].split("\n\n", 1)[0]

    def pars(name):
        return {
            a: int(v)
            for a, v in re.findall(r"\| \.([LFE]) => ⟨(\d+),", declaration(name))
        }

    families = [("L", "LL20", "LL10"), ("F", "FL21", "FL11"), ("E", "EL21", "EL11")]
    d = {
        name: ceil(inflate(rec, 2**64, BUDGET).hi) for name, rec in points["64"].items()
    }
    ord_, res_ = pars("tailOrdinary"), pars("tailReserved")
    for field, n0, n1 in families:
        assert max(d[n0], d[n1]) <= ord_[field] and d[n1] <= res_[field]
    caps = {
        a + b: int(v)
        for a, b, v in re.findall(
            r"\| \.([LFE]), \.([LFE]) => (\d+)", declaration("tailFieldCap")
        )
    }
    assert len(caps) == 9
    for pair, v in caps.items():
        assert d[PAIR[frozenset(pair)]] <= v
    print(
        "Bound the ten nonroot spectral cuts and four observed-state compressions to all 310 class-three band records, the 18 high-root cells to the paper and the nine high bands, and all twelve both-class cuts to the separate tail datum."
    )
