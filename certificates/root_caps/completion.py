"""Check the final root reweighting in the paper's existing completion records."""
from fractions import Fraction
from math import ceil
import re

from geometry import LEAN


def field(record, label):
    return re.search(r"^  " + label + r"\n((?:    \| .*\n)+)", record, re.M)[1]


def weights(record, label):
    entries = re.findall(r"\| \.([LDSRC]), \.([LDSRC]) => ([0-9 /]+)$", field(record, label), re.M)
    assert len(entries) == 25
    return {a + b: Fraction(x.replace(" ", "")) for a, b, x in entries}


def parameters(record, label):
    entries = re.findall(r"\| \.([LFE]) => ⟨([^⟩]+)⟩", field(record, label))
    assert len(entries) == 3
    return {k: [Fraction(x.replace(" ", "")) for x in row.split(",")] for k, row in entries}


def completion_records():
    chunks = LEAN / "UpperRecords/CompletionData"
    records = {}
    for path in sorted(chunks.glob("Chunk*.lean")):
        for match in re.finditer(r"def record(\d+) : CompletionRecord where\n(.*?)\ntheorem", path.read_text(), re.S):
            i = int(match[1])
            assert i not in records
            records[i] = match[2]
    assert len(records) == 310
    return records


def check_completion(bands):
    records = completion_records()
    checks = 0
    for i, band in enumerate(bands):
        record = records[i]
        p, stop, budget = map(int, re.search(r"start := (\d+)\n  stop := (\d+)\n  budget := (\d+)", record).groups())
        assert p == int(band["X"]) and budget == int(band["L"])
        assert stop == (int(bands[i + 1]["X"]) if i + 1 < len(bands) else 2**52)
        ordinary, reserved, cap = (weights(record, k) for k in ("w", "v", "cap"))
        base, reserve = (parameters(record, k) for k in ("ord", "res"))
        assert ordinary["LL"] == 1 and base["L"][0] >= Fraction(band["LL20_d"])
        assert cap["LL"] == Fraction(band["LL22_d"])
        base["L"][0] = max(Fraction(band["LL20_refined_d"]), reserve["L"][0])
        cap["LL"] = Fraction(band["LL22_refined_d"])
        h = max(base["L"][0] / ordinary["LD"], base["L"][0] / ordinary["DL"], cap["LL"] / reserved["LL"])
        h = Fraction(ceil(h * 10**12), 10**12)
        assert 0 < h < 1 and h == Fraction(band["h"])
        for state in ordinary:
            if state != "LL":
                ordinary[state] *= h
            reserved[state] *= h
        for w, params in ((ordinary, base), (reserved, reserve)):
            for other, family in zip("LDSRC", "LFEEE"):
                d, f, corr, variance = params[family]
                for states in ((t + other for t in "LDSRC"), (other + t for t in "LDSRC")):
                    ll, dd, ss, rr, cc = (w[state] for state in states)
                    assert dd >= d * ll and ss >= variance * dd
                    assert rr >= f * dd + corr * ss and cc * ss >= rr**2
                    checks += 4
        for state in ordinary:
            assert reserved[state] >= ordinary[state] * cap[state]
            checks += 1
    assert checks == len(bands) * 105
    print(f"Reproduced all {len(bands)} selected weight factors and checked {checks:,} completion inequalities.")
