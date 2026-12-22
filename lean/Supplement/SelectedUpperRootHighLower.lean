module

public import Supplement.SelectedUpperRootHighResidual
public import Supplement.SelectedUpperSectorSchur
public import Sarkozy.DLK.Basic

/-! Full, signed lower bounds on the two physical high roots. The pure lower
constants are 109 for LL20 from 2^66 and 44 for LL22 from 2^67. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame

open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.Extraction Sarkozy.InfluenceGlue
open scoped InnerProductSpace
variable (c : Cut) {p : ℕ} [Fact p.Prime]
  (hp : lowerAnchor c ≤ p) (hw : WeilBound (ZMod p)) (h4 : FourCycleBound p)
  (hne : (injLabellings (ZMod p) (physical c).G).Nonempty)

include hp hw h4 in
theorem high_normalizer : (999/1000:ℝ) ≤ Cx.Z0 (physical c) hne := by
  let e := cutOne (physical c) hne
  have hu : ‖e‖=1 := norm_cutOne (physical c) hne
  have hh : ⟪e,e⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
  have h64 := (anchor64 c).trans hp
  have he := residual c hp hw h4 hne e e
  rw [inner_sub_right,hu,mul_one,mul_one] at he
  have hs := row_mean c (by omega) hw hne
  change |⟪e,l2Map ((physical c).halfLaw hne) (star c p)⟫_ℝ| ≤ _ at hs
  have h := Cx.inner_K0_one (physical c) hne
  rw [Cx.K0_expansion (physical c) hne (by omega),stars_c (physical c) (by omega) hne] at h
  change ⟪e, ⟪e,e⟫_ℝ • e + (l2Map ((physical c).halfLaw hne) (star c p)+_ • e)+_ - _⟫_ℝ=_ at h
  rw [hh,one_smul,inner_sub_right,inner_add_right,inner_add_right,inner_add_right,inner_smul_right,hh,mul_one] at h
  have hz : (2*(rowPrice c:ℝ)+(residualPrice c:ℝ))*(lowerScale c:ℝ)⁻¹ ≤ 1/1000 := by
    cases c <;> norm_num [rowPrice,residualPrice,lowerScale]
  have hz' := (mul_le_mul_of_nonneg_left (high_rate c hp) (by positivity : 0 ≤ 2*(rowPrice c:ℝ)+(residualPrice c:ℝ))).trans hz
  linarith only [h,(abs_le.mp hs).1,(abs_le.mp he).1,hz']

include hp hw h4 in
theorem high_mixed (v : Space c p) (hv : ⟪v,cutOne (physical c) hne⟫_ℝ=0) :
    |⟪v,cutOp (physical c) hne (cutOne (physical c) hne)⟫_ℝ| ≤ (420000*rp p)*‖v‖ := by
  let e := cutOne (physical c) hne
  have h64 := (anchor64 c).trans hp
  have hZ := high_normalizer c hp hw h4 hne
  have hZi := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<999/1000) hZ
  rw [one_div,one_div] at hZi
  have hs := row_mixed c (by omega) hw hne v hv
  have he := residual c hp hw h4 hne v e
  rw [show ‖e‖=1 from norm_cutOne (physical c) hne,mul_one] at he
  rw [Cx.cutOp_eq_K0 (physical c) hne,inner_smul_right,abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ Cx.Z0 (physical c) hne)),
    Cx.K0_expansion (physical c) hne (by omega),inner_sub_right,inner_add_right,inner_add_right,
    inner_smul_right,hv,mul_zero,zero_add,add_sub_assoc,←inner_sub_right]
  have herr := (abs_add_le _ _).trans (add_le_add hs he)
  apply (mul_le_mul hZi herr (abs_nonneg _) (by norm_num)).trans
  have hprice : (999/1000:ℝ)⁻¹*((rowPrice c:ℝ)+(residualPrice c:ℝ)) ≤ 420000 := by cases c <;> norm_num [rowPrice,residualPrice]
  have hr : 0≤rp p := by unfold rp; positivity
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprice hr) (norm_nonneg v)]

include hp hw h4 in
theorem high_lower (hp3 : p%4=3) (v : Space c p) :
    -((lowerPrice c:ℝ)*rp p)*‖v‖^2 ≤ ⟪v,cutOp (physical c) hne v⟫_ℝ := by
  have h64 := (anchor64 c).trans hp
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hrp := (Rat.cast_nonneg (K:=ℝ)).mpr (raw_nonneg c)
  apply Layer.lower_of_star_and_residual (physical c) hne (by omega)
    (z:=999/1000) (R:=(residualPrice c:ℝ)*rp p)
    (lam:=rp p*(rawPrice c:ℝ)*(1+(featurePrice:ℝ)*rp p)) (δ:=420000*rp p)
    (by norm_num) (high_normalizer c hp hw h4 hne) (by positivity) (by positivity) _ _ _ _ (high_mixed c hp hw h4 hne) v
  · have htest : rawPrice c*(1+(featurePrice:ℚ)/(lowerScale c))+(residualPrice c:ℚ) ≤
        (lowerPrice c:ℚ)*(999/1000) := by cases c <;> decide +kernel
    have htestR := (Rat.cast_le (K:=ℝ)).mpr htest
    push_cast at htestR
    rw [div_eq_mul_inv] at htestR
    have hbound := (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (high_rate c hp) (Nat.cast_nonneg featurePrice)) 1) hrp) (residualPrice c:ℝ)).trans htestR
    nlinarith only [mul_le_mul_of_nonneg_right hbound hr]
  · have htest : (residualPrice c:ℚ)+420000^2/(lowerScale c)*(999/1000) ≤ (lowerPrice c:ℚ)*(999/1000) := by cases c <;> decide +kernel
    have htestR := (Rat.cast_le (K:=ℝ)).mpr htest
    push_cast at htestR
    rw [div_eq_mul_inv] at htestR
    have hbound := (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (high_rate c hp)
      (by norm_num : (0:ℝ)≤420000^2)) (by norm_num : (0:ℝ)≤999/1000)) (residualPrice c:ℝ)).trans htestR
    nlinarith only [mul_le_mul_of_nonneg_right hbound hr]
  · intro u hu
    have h := (abs_le.mp (star_form c (by omega) hp3 hw hne u hu)).1
    linarith only [h]
  · intro u
    have h := (abs_le.mp (residual c hp hw h4 hne u u)).1
    rw [←sq] at h
    linarith only [h]

end Sarkozy.RecordInduction.UpperPrime.RootFrame
