"""Generate candidate lower decimal endpoints for the 302 low-band logarithms.

The Lean checker independently proves each bracket by exponentiation.
"""
import argparse
import csv
from decimal import Decimal, localcontext
from pathlib import Path

HERE = Path(__file__).resolve().parent


def render():
    with (HERE.parents[1] / "certificates/root_caps/data/bands.txt").open() as f:
        starts = [int(row["X"]) for row in csv.DictReader(f, delimiter=" ")]
    endpoints = starts + [2**52]
    if len(endpoints) != 302 or endpoints != sorted(set(endpoints)):
        raise ValueError("expected 302 ordered low-band endpoints")
    with localcontext() as ctx:
        ctx.prec = 130
        digits = [int(Decimal(x).ln().scaleb(78)) for x in endpoints]
    return """module

public import Mathlib.Data.Nat.Basic

/-! Integer witnesses for the logarithms of the consecutive low-band endpoints. -/

@[expose] public section

namespace Sarkozy.RecordInduction.ChargeIntervals

set_option maxRecDepth 10000 in
def logDigits : Array ℕ := #[
""" + ",\n".join("  " + str(n) for n in digits) + "\n]\n\nend Sarkozy.RecordInduction.ChargeIntervals\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    target = HERE / "ChargeLogDigits.lean"
    contents = render()
    if args.check:
        if target.read_text() != contents:
            raise SystemExit("logarithm witnesses differ")
    else:
        target.write_text(contents)
