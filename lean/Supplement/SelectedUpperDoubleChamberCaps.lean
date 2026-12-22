module

public import Supplement.SelectedUpperDoubleChamberLower
public import Supplement.SelectedUpperEL21SharpNonstar
public import Supplement.SelectedUpperFL21SharpNonstar

/-! Both signs of the published EL21 and FL21 chamber caps at both active anchors. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber

open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.Extraction
open scoped InnerProductSpace

variable (c : Kind) {p : ℕ} [Fact p.Prime]

theorem sharp_residual (hp : 2^47 ≤ p) (hw : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hne : (injLabellings (ZMod p) (data c).G).Nonempty) (v u : Space p) :
    |⟪v,Cx.nsOp (data c) hne u-Cx.collOp (data c) hne u⟫_ℝ| ≤ ((residualPrice:ℝ)/(p:ℝ))*(‖v‖*‖u‖) := by
  have hn : ‖Cx.nsOp (data c) hne u‖ ≤ (3250000/(p:ℝ))*‖u‖ := by
    have h46 : 2^46 ≤ p := by omega
    cases c with
    | el => exact EL21.nonstar_count h46 hw h4 hne u
    | fl => exact FL21.nonstar_count h46 hw h4 hne u
  have he := (norm_sub_le _ _).trans (add_le_add hn (collision_count c hp hw hne u))
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq (by norm_num [residualPrice]; ring))

theorem selected_cap (hi : Bool) (w : Target.Weil) (f : Target.FourCycle) (hp3 : p%4=3)
    (hp : Chamber.anchor hi ≤ p) : UpperCapsPaper.CapPrime (cutCap c) (published c hi).g (published c hi).B p := by
  have h47 : 2^47 ≤ p := (show 2^47 ≤ Chamber.anchor hi by cases hi <;> decide +kernel).trans hp
  have hw := weilBound_of_target w p (by omega)
  have h4 := DLK.fourCycleBound f (p:=p) (by omega)
  have both (hne : (injLabellings (ZMod p) (data c).G).Nonempty) (v : Space p) :=
    And.intro (lower_of_residual c hi hp hp3 hw hne (sharp_residual c h47 hw h4 hne) v)
      (selected_positive c hi w f h47 hne v)
  cases c <;> exact both

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber
