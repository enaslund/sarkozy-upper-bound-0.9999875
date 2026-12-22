module

public import Supplement.FarBandWitness
public import Supplement.FarBandPlanFast

/-! The kernel checks nonnegative integer endpoints directly against the five
subtotal witnesses, with no division in the final comparison. -/

@[expose] public section

namespace Sarkozy.RecordInduction.ChargeIntervals.Fixed

def fastPriceOK (b : ℕ) (p : FarPiece) : Bool :=
  (List.range 5).all fun i =>
    (Fast.block b p.previous p.card (i+3) p.start p.len).any fun upper =>
      decide (upper * farUnits ≤ p.cap (i+3) * grid)

end Sarkozy.RecordInduction.ChargeIntervals.Fixed
