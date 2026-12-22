module

public import Supplement.LedgerInputs

/-! A larger comparison allocation at the same density-induction exponent.
The five robust estimates imply the saving whenever their total is below one. -/
@[expose] public section
namespace Sarkozy.RecordInduction

open Sarkozy.Certificates Sarkozy.Comparison

/-- Additional absolute budget on the joint comparison-and-mean constant. -/
noncomputable def jointAllowance : ℝ := 2/10^9

theorem jointTheta_add_allowance (k : ℕ) (L J W H t : ℝ) :
    jointTheta k L J W (H+t)=jointTheta k L J W H+t := by
  unfold jointTheta
  ring

/-- The increased allocation still gives a strict closing, with the original
price exponent, block scale, density exponent, and six-query wrap. -/
theorem jointTheta_lt_with_allowance (l : PrimitiveLedger) (hl : l.Bounds) :
    jointTheta 6 l.L₀ l.J (wrapCost l) (l.jointConstant+jointAllowance) < 0.999999773 := by
  rw [jointTheta_add_allowance]
  calc _ < closingCap+jointAllowance := add_lt_add_of_lt_of_le (jointTheta_lt_cap l hl) le_rfl
       _ = _ := by norm_num [closingCap,jointAllowance]

theorem jointTheta_lt_one_with_allowance (l : PrimitiveLedger) (hl : l.Bounds) :
    jointTheta 6 l.L₀ l.J (wrapCost l) (l.jointConstant+jointAllowance) < 1 :=
  (jointTheta_lt_with_allowance l hl).trans (by norm_num)

/-- The published saving needs a strict bound below one. The published
certificate is already strict, so its entire distance to one may be spent. -/
theorem jointTheta_lt_with_headroom (l : PrimitiveLedger) (hl : l.Bounds) (t : ℝ) (ht : closingCap+t ≤ 1) :
    jointTheta 6 l.L₀ l.J (wrapCost l) (l.jointConstant+t) < 1 := by
  rw [jointTheta_add_allowance]
  exact ((add_lt_add_of_lt_of_le (jointTheta_lt_cap l hl) (le_refl t))).trans_le ht

/-- Joint price available when keeping one exterior matching site for the
symmetric singleton variance class. -/
noncomputable def singletonExteriorAllowance : ℝ := 113/10^9

theorem jointTheta_lt_singletonExterior (l : PrimitiveLedger) (hl : l.Bounds) :
    jointTheta 6 l.L₀ l.J (wrapCost l) (l.jointConstant+singletonExteriorAllowance) < 0.999999884 := by
  rw [jointTheta_add_allowance]
  calc _ < closingCap+singletonExteriorAllowance := add_lt_add_of_lt_of_le (jointTheta_lt_cap l hl) le_rfl
       _ = _ := by norm_num [closingCap,singletonExteriorAllowance]

end Sarkozy.RecordInduction
