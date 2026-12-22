module

public import Supplement.SelectedUpperFLLower
public import Supplement.SelectedUpperFLSharpNonstar

/-! Both physical FL22 Rayleigh estimates hold at their selected upper anchors. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.FL

open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.Extraction
open scoped InnerProductSpace

variable {p : ℕ} [Fact p.Prime]

theorem sharp_residual (hp : 2^46 ≤ p) (hw : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (v u : Space p) :
    |⟪v,Cx.nsOp D hne u-Cx.collOp D hne u⟫_ℝ| ≤ (1063000/(p:ℝ))*(‖v‖*‖u‖) := by
  have hh := (norm_sub_le _ _).trans (add_le_add (Certificate.nonstar_count hp hw h4 hne u) (collision_count hp hw hne u))
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (by ring))

theorem selected_lower (w : Target.Weil) (f : Target.FourCycle) (hp3 : p%4=3) (hp : PartV.P3 ≤ p)
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (v : Space p) :
    -(((commonParams (decide (2^48 ≤ p)) .fl).g:ℝ)*(Real.sqrt p)⁻¹)*‖v‖^2 ≤ ⟪v,cutOp D hne v⟫_ℝ := by
  have h47 := (show 2^47 ≤ PartV.P3 by decide +kernel).trans hp
  have hW := weilBound_of_target w p (by omega)
  have h4 := DLK.fourCycleBound f (p:=p) (by omega)
  have hA : Chamber.anchor (decide (2^48 ≤ p)) ≤ p := by
    by_cases h : 2^48 ≤ p
    · rw [decide_eq_true h]
      exact h
    · rw [decide_eq_false h]
      exact h47
  exact lower_of_residual _ hA hp3 hW hne (sharp_residual (by omega) hW h4 hne) v

theorem selected_cap (w : Target.Weil) (f : Target.FourCycle) (hp3 : p%4=3) (hp : PartV.P3 ≤ p) :
    CommonPrimeEstimate p (decide (2^48 ≤ p)) .fl :=
  fun hne v => ⟨selected_lower w f hp3 hp hne v,selected_positive w f hp hne v⟩

end Sarkozy.RecordInduction.UpperPrime.FL
