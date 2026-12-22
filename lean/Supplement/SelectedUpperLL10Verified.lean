module

public import Supplement.SelectedUpperLL10Lower
public import Supplement.SelectedUpperLL10SharpNonstar

/-! Both physical LL10 Rayleigh estimates hold at their selected upper anchors. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.LL10

open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.Extraction
open scoped InnerProductSpace

variable {p : ℕ} [Fact p.Prime]

theorem sharp_residual (hp : 2^46 ≤ p) (hw : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (v u : Space p) :
    |⟪v,Cx.nsOp D hne u-Cx.collOp D hne u⟫_ℝ| ≤ (2796000/(p:ℝ))*(‖v‖*‖u‖) := by
  have hh := (norm_sub_le _ _).trans (add_le_add (Certificate.nonstar_count hp hw h4 hne u) (collision_count hp hw hne u))
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (by ring))

theorem selected_lower (hi : Bool) (w : Target.Weil) (f : Target.FourCycle) (hp3 : p%4=3)
    (hp : Chamber.anchor hi ≤ p) (hne : (injLabellings (ZMod p) D.G).Nonempty) (v : Space p) :
    -(((published hi).g:ℝ)*(Real.sqrt p)⁻¹)*‖v‖^2 ≤ ⟪v,cutOp D hne v⟫_ℝ := by
  have h46 := (Chamber.anchor46 hi).trans hp
  have hw := weilBound_of_target w p (by omega)
  have h4 := DLK.fourCycleBound f (p:=p) (by omega)
  exact lower_of_residual hi hp hp3 hw hne (sharp_residual h46 hw h4 hne) v

theorem selected_cap (hi : Bool) (w : Target.Weil) (f : Target.FourCycle) (hp3 : p%4=3)
    (hp : Chamber.anchor hi ≤ p) :
    UpperCapsPaper.CapPrime .LL10 (published hi).g (published hi).B p := by
  have h47 : 2^47 ≤ p := (show 2^47 ≤ Chamber.anchor hi by cases hi <;> decide +kernel).trans hp
  exact fun hne v => ⟨selected_lower hi w f hp3 hp hne v,selected_positive hi w f h47 hne v⟩

end Sarkozy.RecordInduction.UpperPrime.LL10
