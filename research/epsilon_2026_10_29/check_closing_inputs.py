"""Compare the portable terminal scalar inputs to the complete research assemblies."""
import argparse
from fractions import Fraction as F
import json
from math import ceil, floor
from pathlib import Path

HERE = Path(__file__).resolve().parent
INPUT = HERE.parents[1] / "certificates/root_caps/data/closing_inputs.json"


def interval(row):
    return tuple(F(row[k]) for k in (("lo", "hi") if "lo" in row else ("lower", "upper")))


def extract(author, middle, review):
    selected = author["results"][0]
    sym, skew = [interval(v) for v in selected["finite_upper"]]
    assert sym[0] == sym[1] and skew[0] == skew[1]
    charges = {"S_other": ("S", sym[0]), "A_other": ("A", skew[0]), "T_other": ("T", sym[0] + skew[0])}
    inputs = {}
    def register(name, row, subtract=F(0)):
        lo, hi = interval(row)
        inputs.setdefault(name, []).append((lo-subtract, hi-subtract))
    for data in (selected["complete_base"], middle):
        for name in ("B", "D", "L", "RI", "U"):
            register(name, data["ledger"][name])
        for name, (key, deduct) in charges.items():
            register(name, data["ledger"][key], deduct)
        for name in ("variance", "mean_error"):
            register(name, data["components"][name])
    register("native", selected["native_survivor"])
    for name in ("native", "x", "U", "V"):
        register(name, review[name])
    scale = 10**40
    def fixed(n):
        return f"{n//scale}.{n%scale:040d}"
    values = {}
    for name, ranges in inputs.items():
        assert max(lo for lo, _ in ranges) <= min(hi for _, hi in ranges), name
        values[name] = [fixed(floor(min(lo for lo, _ in ranges)*scale)),
                        fixed(ceil(max(hi for _, hi in ranges)*scale))]
    return values


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--author", type=Path, required=True)
    p.add_argument("--middle", type=Path, required=True)
    p.add_argument("--review", type=Path, required=True)
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    rows = extract(*(json.loads(path.read_text()) for path in (args.author, args.middle, args.review)))
    if args.write:
        INPUT.write_text(json.dumps(rows, sort_keys=True, indent=2) + "\n")
    else:
        assert json.loads(INPUT.read_text()) == rows, "Portable terminal scalar inputs differ"
    print(f"Verified {len(rows)} terminal scalar inputs against the complete research assemblies.")
