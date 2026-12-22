module

public import Supplement.RecordInduction

/-! A rational sufficient price for the one remaining signed comparison. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.PublishedBound

open Sarkozy.Comparison

/-- Coefficient of Y in the remaining signed comparison, before division by 64. -/
def signedBudget : ℚ := 24.02222743

/-- The joint allowance after adding the certified middle charge. -/
def jointBudget : ℚ := (signedBudget + 23.03106471) / 64

theorem signedBudget_eq : 64 * (jointBudget : ℝ) - 2303106471/100000000 = (signedBudget : ℝ) := by
  norm_num [signedBudget, jointBudget]

/-- The outward evaluation at a proposed signed price, using exactly the
primitive and wrapping endpoints of the published induction. -/
def outwardTotal (free : ℚ) : ℚ :=
  (63/64) * 0.000507024733 +
    2.373803797078 * expTInterval.hi * (1.252937308029/2)^6 +
    2.373803797078 * expSplusInterval.hi * ((1 + 1.252937308029/2 * expWrapInterval.hi)^6 - 1) +
    (free + 23.03106471)/64

/-- The next price in units of 10⁻⁸ already exceeds one in this outward
evaluation. The recorded lower margin and this upper threshold are rational. -/
theorem adjacent_prices : outwardTotal signedBudget < 1 - 28/10^12 ∧ 1 < outwardTotal (signedBudget + 1/10^8) := by
  norm_num [outwardTotal,signedBudget,expTInterval,expSplusInterval,expWrapInterval]

theorem ledger_le_outward (l : PrimitiveLedger) (h : l.Bounds) (free : ℚ) :
    jointTheta 6 l.L₀ l.J (wrapCost l) (((free + 23.03106471) / 64 : ℚ) : ℝ) ≤ (outwardTotal free : ℝ) := by
  unfold jointTheta outwardTotal
  rw [show (1 - ((2:ℝ)^6)⁻¹) = 63/64 by norm_num]
  push_cast
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h.L₀_le (by norm_num : (0:ℝ) ≤ 63/64)) (l.J_le h)) (wrapCost_le l h)) le_rfl

/-- The upper endpoints for L₀, J and the wrap cost leave a strict margin at this price. -/
theorem closes_with_margin (l : PrimitiveLedger) (h : l.Bounds) :
    jointTheta 6 l.L₀ l.J (wrapCost l) (jointBudget : ℝ) < 1 - 28/10^12 :=
  (ledger_le_outward l h signedBudget).trans_lt (by
    have hq : (outwardTotal signedBudget : ℝ) < ((1 - 28/10^12 : ℚ) : ℝ) :=
      Rat.cast_lt.mpr adjacent_prices.1
    push_cast at hq
    exact hq)

theorem closes (l : PrimitiveLedger) (h : l.Bounds) :
    jointTheta 6 l.L₀ l.J (wrapCost l) (jointBudget : ℝ) < 1 :=
  (closes_with_margin l h).trans (by norm_num)

end Sarkozy.RecordInduction.Selected.PublishedBound
