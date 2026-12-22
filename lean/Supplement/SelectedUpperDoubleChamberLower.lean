module

public import Supplement.SelectedUpperDoubleChamberStarForm
public import Supplement.SelectedUpperDoubleChamberPositive
public import Supplement.SelectedUpperSectorSchur

/-! Lower estimates for the two eighteen-site chamber cuts using translation sectors. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber

open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings
open scoped InnerProductSpace

abbrev residualPrice : ℕ := 3400000
abbrev mixedPrice : ℕ := 4400
abbrev zPrice : ℚ := 999/1000

private theorem z_cast : (zPrice:ℝ) = 999/1000 := by norm_num [zPrice]

variable (c : Kind) (hi : Bool) {p : ℕ} [Fact p.Prime]
  (hp : Chamber.anchor hi ≤ p) (hp3 : p%4=3) (hW : WeilBound (ZMod p))
  (hne : (injLabellings (ZMod p) (data c).G).Nonempty)
  (err : ∀ v u : Space p, |⟪v,Cx.nsOp (data c) hne u-Cx.collOp (data c) hne u⟫_ℝ| ≤
      ((residualPrice:ℝ)/(p:ℝ))*(‖v‖*‖u‖))

include hp hp3 hW err in
theorem lower_of_residual (v : Space p) :
    -(((published c hi).g:ℝ)*rp p)*‖v‖^2 ≤ ⟪v,cutOp (data c) hne v⟫_ℝ := by
  have h47 : 2^47 ≤ p := (show 2^47 ≤ Chamber.anchor hi by cases hi <;> decide +kernel).trans hp
  have hcoarse (v u : Space p) :
      |⟪v,Cx.nsOp (data c) hne u-Cx.collOp (data c) hne u⟫_ℝ| ≤ (3690150000/(p:ℝ))*(‖v‖*‖u‖) :=
    (err v u).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num [residualPrice]) (Nat.cast_nonneg p)) (by positivity))
  have hrate := Chamber.anchor_rate hi hp
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hg : 0 ≤ (published c hi).g := by cases c <;> cases hi <;> decide +kernel
  have hgR := (Rat.cast_nonneg (K:=ℝ)).mpr hg
  have raw := (Rat.cast_nonneg (K:=ℝ)).mpr (Frame.rawPrice_nonneg c)
  have hZ : (zPrice:ℝ) ≤ Cx.Z0 (data c) hne := by
    simpa only [zPrice,Rat.cast_div,Rat.cast_ofNat] using normalizer c h47 hW hne hcoarse
  apply Layer.lower_of_star_and_residual (data c) hne (by omega)
    (z:=(zPrice:ℝ)) (R:=(residualPrice:ℝ)*rp p^2) (lam:=rp p*(Frame.rawPrice c:ℝ)*(1+(Frame.featurePrice:ℝ)*rp p))
    (δ:=(mixedPrice:ℝ)*rp p) (by norm_num [zPrice]) hZ (mul_nonneg hgR hr) (by positivity) _ _ _ _ _ v
  · have htest : Frame.rawPrice c*(1+(Frame.featurePrice:ℚ)/(Chamber.scale hi))+
        (residualPrice:ℚ)/(Chamber.scale hi) ≤ (published c hi).g*zPrice := by
      cases c <;> cases hi <;> decide +kernel
    have htestR := (Rat.cast_le (K:=ℝ)).mpr htest
    push_cast at htestR
    rw [div_eq_mul_inv,div_eq_mul_inv] at htestR
    have hbound := (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hrate
      (Nat.cast_nonneg Frame.featurePrice)) 1) raw) (mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg residualPrice))).trans htestR
    rw [z_cast]
    nlinarith only [mul_le_mul_of_nonneg_left hbound hr]
  · have htest : ((residualPrice:ℚ)+(mixedPrice:ℚ)^2*zPrice)/(Chamber.scale hi) ≤ (published c hi).g*zPrice := by
      cases c <;> cases hi <;> decide +kernel
    have htestR := (Rat.cast_le (K:=ℝ)).mpr htest
    push_cast at htestR
    rw [div_eq_mul_inv] at htestR
    have hz0 : 0 ≤ (zPrice:ℝ) := (Rat.cast_nonneg (K:=ℝ)).mpr (by decide +kernel : 0 ≤ zPrice)
    have hbound := (mul_le_mul_of_nonneg_left hrate (show (0:ℝ) ≤ residualPrice+(mixedPrice:ℝ)^2*(999/1000) by positivity)).trans htestR
    rw [z_cast]
    nlinarith only [mul_le_mul_of_nonneg_left hbound hr]
  · intro u hu
    have h := (abs_le.mp (star_form c ((Chamber.anchor46 hi).trans hp) hp3 hW hne u hu)).1
    linarith only [h]
  · intro u
    have h := (abs_le.mp (err u u)).1
    rw [←sq,div_eq_mul_inv,←rp_sq] at h
    linarith only [h]
  · intro u hu
    apply (mixed c h47 hW hne hcoarse u hu).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<999/1000),div_eq_mul_inv,←rp_sq]
    have htest : (lead c:ℚ)+(3690150000+(corr c:ℚ))/(Chamber.scale hi) ≤ mixedPrice*zPrice := by
      cases c <;> cases hi <;> decide +kernel
    have htestR := (Rat.cast_le (K:=ℝ)).mpr htest
    push_cast at htestR
    rw [div_eq_mul_inv] at htestR
    have hbound := (add_le_add_right (mul_le_mul_of_nonneg_left hrate (show (0:ℝ) ≤ 3690150000+(corr c:ℝ) by positivity)) (lead c:ℝ)).trans htestR
    have h := mul_le_mul_of_nonneg_right hbound hr
    norm_num [zPrice] at h
    nlinarith only [h]

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber
