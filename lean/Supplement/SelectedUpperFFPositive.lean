module

public import Supplement.SelectedUpperFFSchur
public import Supplement.SelectedUpperFFClassBounds
public import Supplement.SelectedUpperFFCollisionCount
public import Supplement.SelectedOrbitOperators
public import Sarkozy.DLK.Basic

/-! Positive FF22 envelope at both selected anchors. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.FF

open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue Sarkozy.Extraction
open scoped InnerProductSpace
variable {p : ℕ} [Fact p.Prime] (hp : 2^46 ≤ p) (hW : WeilBound (ZMod p))
  (h4 : FourCycleBound p) (hne : (injLabellings (ZMod p) D.G).Nonempty)

include hp hW h4 in
theorem err_form (v u : Space p) :
    |⟪v,Cx.nsOp D hne u-Cx.collOp D hne u⟫_ℝ| ≤ (1905/(p:ℝ))*(‖v‖*‖u‖) := by
  have he := (norm_sub_le _ _).trans (add_le_add (Certificate.nonstar_count hp hW h4 hne u)
    (collision_count hp hW hne u))
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq (by ring))

theorem selected_positive (w : Target.Weil) (f : Target.FourCycle) (h : PartV.P3 ≤ p)
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (v : Space p) :
    ⟪v,cutOp D hne v⟫_ℝ ≤ (1+((commonParams (decide (2^48 ≤ p)) .ff).B:ℝ)/p)*‖v‖^2 := by
  have h47 : 2^47 ≤ p := (show 2^47 ≤ PartV.P3 by decide +kernel).trans h
  apply (positive_of_error (weilBound_of_target w p (by omega)) hne (err_form (by omega) (weilBound_of_target w p (by omega)) (DLK.fourCycleBound f (by omega)) hne) h47 v).trans
  have hB : ∀ b : Bool, (16001390/1000000:ℚ) ≤ (commonParams b .ff).B := by decide +kernel
  have hb := (Rat.cast_le (K:=ℝ)).mpr (hB (decide (2^48 ≤ p)))
  push_cast at hb
  exact mul_le_mul_of_nonneg_right (add_le_add_right (div_le_div_of_nonneg_right hb (Nat.cast_nonneg p)) _) (sq_nonneg _)

end Sarkozy.RecordInduction.UpperPrime.FF
