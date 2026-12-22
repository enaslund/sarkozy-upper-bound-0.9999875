"""Regenerate the final upper-price Lean witnesses from the portable band calculator."""

import argparse
import csv
from fractions import Fraction
from math import ceil, isqrt
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "certificates" / "root_caps"))
import prices


def render():
    with (prices.DATA / "bands.txt").open() as f:
        factors = {int(row["X"]): Fraction(row["h"]) for row in csv.DictReader(f, delimiter=" ")}
    records, ledgers, runs = prices.completion_records(), prices.ledger_rows(), prices.far_runs()
    rows = []
    totals = [0, 0]
    for i in range(310):
        record = records[i]
        x, y, budget = map(int, re.search(
            r"start := (\d+)\n  stop := (\d+)\n  budget := (\d+)", record
        ).groups())
        w, v = (prices.weights(record, key) for key in ("w", "v"))
        h = factors[x] if i < 301 else Fraction(1)
        # A short rational lower radius suffices, including zero on the very last band.
        n = isqrt(10**50 // y)
        r = Fraction(n, 10**25)
        mass = sum(prices.MULT[a] * prices.MULT[b] * (w[a+b] + r * v[a+b])
                   * r**(prices.DEG[a] + prices.DEG[b]) for a in prices.DEG for b in prices.DEG)
        inv = ceil(10**30 / (1 + h * (mass - 1)))
        polys = prices.coefficients(w, v, ledgers[i], refined=True)
        bounded, _ = prices.charges(x, y, budget, runs.get(i), prices.FINAL_A)
        charge = [ceil(Fraction(bounded[d].hi) * 10**65) for d in range(3, 8)]
        # Denominators 10^30 and 10^65, with the row cap stored in units of 10^-20.
        cap = [ceil(h * inv * sum(polys[d][j] * charge[d-3] for d in range(3, 8)) / 10**75)
               for j in range(2)]
        for j in range(2):
            totals[j] += cap[j]
        rows.append(f"    ⟨{n}, {inv}, #[{', '.join(map(str, charge))}], {cap[0]}, {cap[1]}⟩")
    assert totals[0] < 871862588600000000 and totals[1] < 286838757600000000, totals
    return """module

public import Mathlib.Data.Rat.Defs

/-! Outward upper-price witnesses. Regenerate with Supplement/upper_prices.py. -/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrice

structure BandRow where
  radius : ℕ
  inverse : ℕ
  charges : Array ℕ
  sym : ℕ
  skew : ℕ
  deriving Inhabited

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def rows : Array BandRow := #[
""" + ",\n".join(rows) + "\n  ]\n\nend Sarkozy.RecordInduction.UpperPrice\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = render()
    dest = HERE / "UpperPriceRows.lean"
    if args.check:
        if dest.read_text() != result:
            raise SystemExit("upper-price witnesses differ")
    else:
        dest.write_text(result)
