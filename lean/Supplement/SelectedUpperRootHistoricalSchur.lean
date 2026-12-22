module

public import Supplement.SelectedUpperRootHistoricalResidual
public import Supplement.SelectedUpperSectorSchur
public import Sarkozy.DLK.Basic

/-! The normalized full physical root forms from 2^52 upward, conditional
only on the finite original historical span and the literature estimates. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.HistoricalGrid
open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue
open scoped InnerProductSpace

variable (c : Cut) (late : Stage) {p : ℕ} [Fact p.Prime] (hp : floor late ≤ p) (paid : Paid c)
  (hp3 : p%4=3) (W : Target.Weil) (M : Target.MovingRoot) (F : Target.FourCycle)
  (hne : (injLabellings (ZMod p) (physical c).G).Nonempty)

include hp paid hp3 W M F in
theorem grid_mixed (v : Space c p) (hv : ⟪v,cutOne (physical c) hne⟫_ℝ=0) :
    |⟪v,cutOp (physical c) hne (cutOne (physical c) hne)⟫_ℝ| ≤ ((mixed c late:ℝ)*rp p)*‖v‖ := by
  let D := physical c
  let e := cutOne D hne
  let H := l2Map (D.halfLaw hne) (star c p)
  have h64 := (floor52 late).trans hp
  have hw := weilBound_of_target W p (by omega)
  have h4 := DLK.fourCycleBound (p:=p) F (by omega)
  have hZ := normalizer c late hp paid hw h4 hne hp3 W M
  have hZi := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<99999/100000) hZ
  rw [one_div,one_div] at hZi
  have hS := centered_star c late hp hp3 W M hne
  change ‖H-⟪e,H⟫_ℝ • e‖ ≤ _ at hS
  have hs : |⟪v,starOp (physical c) hne e⟫_ℝ| ≤ (rp p*(marginal c late:ℝ))*‖v‖ := by
    rw [stars_c (physical c) (by omega) hne,inner_add_right,inner_smul_right,hv,mul_zero,add_zero]
    have hc := abs_real_inner_le_norm v (H-⟪e,H⟫_ℝ • e)
    rw [inner_sub_right,inner_smul_right,show ⟪v,e⟫_ℝ=0 from hv,mul_zero,sub_zero] at hc
    exact hc.trans ((mul_le_mul_of_nonneg_left hS (norm_nonneg v)).trans_eq (mul_comm ..))
  have he := residual c late hp paid hw h4 hne v e
  rw [show ‖e‖=1 from norm_cutOne D hne,mul_one] at he
  rw [Cx.cutOp_eq_K0 (physical c) hne,inner_smul_right,abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ Cx.Z0 (physical c) hne)),
    Cx.K0_expansion (physical c) hne (by omega),inner_sub_right,inner_add_right,inner_add_right,
    inner_smul_right,hv,mul_zero,zero_add,add_sub_assoc,←inner_sub_right]
  have herr := (abs_add_le _ _).trans (add_le_add hs he)
  apply (mul_le_mul hZi herr (abs_nonneg _) (by norm_num)).trans
  have hprice : (99999/100000:ℝ)⁻¹*((marginal c late:ℝ)+(R c late:ℝ)) ≤ mixed c late := by
    cases c <;> cases late <;> norm_num [marginal,R,mixed]
  have hr : 0 ≤ rp p := by unfold rp; positivity
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprice hr) (norm_nonneg v)]

include hp paid hp3 W M F in
theorem grid_upper (v : Space c p) :
    ⟪v,cutOp (physical c) hne v⟫_ℝ ≤ (1+(upper c late:ℝ)/p)*‖v‖^2 := by
  have h64 := (floor52 late).trans hp
  have hw := weilBound_of_target W p (by omega)
  have h4 := DLK.fourCycleBound (p:=p) F (by omega)
  have hZ := normalizer c late hp paid hw h4 hne hp3 W M
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have h := Layer.upper (physical c) hne (δ:=(mixed c late:ℝ)*rp p) (ε:=1/100000) (by norm_num)
    (grid_mixed c late hp paid hp3 W M F hne) (fun u huI hu => by
      rw [Cx.cutOp_eq_K0 (physical c) hne,inner_smul_right,←div_eq_inv_mul,
        div_le_iff₀ (by linarith : 0 < Cx.Z0 (physical c) hne),Cx.K0_expansion (physical c) hne (by omega),
        hu,zero_smul,zero_add,inner_sub_right,inner_add_right,Layer.star_centered (physical c) hne u huI hu,
        zero_add,←inner_sub_right]
      have he := (abs_le.mp (residual c late hp paid hw h4 hne u u)).2
      rw [←sq] at he
      apply he.trans
      have htest : (R c late:ℝ)*(scale late:ℝ)⁻¹ ≤ (1/100000)*(99999/100000) := by
        have hq := (Rat.cast_le (K:=ℝ)).mpr (show R c late*(scale late:ℚ)⁻¹ ≤ (1/100000)*(99999/100000) by cases c <;> cases late <;> decide +kernel)
        push_cast at hq
        exact hq
      have he' := (mul_le_mul_of_nonneg_left (rate late hp) (R_nonneg c late)).trans
        (htest.trans (mul_le_mul_of_nonneg_left hZ (by norm_num)))
      nlinarith only [mul_le_mul_of_nonneg_right he' (sq_nonneg ‖u‖)]) v
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply add_le_add_right
  rw [mul_pow,rp_sq,div_eq_mul_inv (upper c late:ℝ)]
  have htest : (mixed c late:ℝ)^2/(1-1/100000) ≤ upper c late := by
    cases c <;> cases late <;> norm_num [mixed,upper]
  calc _ = ((mixed c late:ℝ)^2/(1-1/100000))*(p:ℝ)⁻¹ := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right htest (by positivity)


include hp paid hp3 W M F in
theorem grid_lower (v : Space c p) :
    -((lower c late:ℝ)*rp p)*‖v‖^2 ≤ ⟪v,cutOp (physical c) hne v⟫_ℝ := by
  have h64 := (floor52 late).trans hp
  have hw := weilBound_of_target W p (by omega)
  have h4 := DLK.fourCycleBound (p:=p) F (by omega)
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hrp := (Rat.cast_nonneg (K:=ℝ)).mpr (raw_nonneg c)
  apply Layer.lower_of_star_and_residual (physical c) hne (by omega)
    (z:=99999/100000) (R:=(R c late:ℝ)*rp p)
    (lam:=rp p*(rawPrice c:ℝ)*(1+(featurePrice:ℝ)*rp p)) (δ:=(mixed c late:ℝ)*rp p)
    (by norm_num) (normalizer c late hp paid hw h4 hne hp3 W M) (by positivity) (mul_nonneg (R_nonneg c late) hr) _ _ _ _ (grid_mixed c late hp paid hp3 W M F hne) v
  · have htest : rawPrice c*(1+(featurePrice:ℚ)/(scale late))+(R c late:ℚ) ≤
        (lower c late:ℚ)*(99999/100000) := by cases c <;> cases late <;> decide +kernel
    have htestR := (Rat.cast_le (K:=ℝ)).mpr htest
    push_cast at htestR
    rw [div_eq_mul_inv] at htestR
    have hbound := (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (rate late hp) (Nat.cast_nonneg featurePrice)) 1) hrp) (R c late:ℝ)).trans htestR
    nlinarith only [mul_le_mul_of_nonneg_right hbound hr]
  · have htest : (R c late:ℚ)+(mixed c late:ℚ)^2/(scale late)*(99999/100000) ≤ (lower c late:ℚ)*(99999/100000) := by cases c <;> cases late <;> decide +kernel
    have htestR := (Rat.cast_le (K:=ℝ)).mpr htest
    push_cast at htestR
    rw [div_eq_mul_inv] at htestR
    have hbound := (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rate late hp)
      (sq_nonneg (mixed c late:ℝ))) (by norm_num : (0:ℝ)≤99999/100000)) (R c late:ℝ)).trans htestR
    nlinarith only [mul_le_mul_of_nonneg_right hbound hr]
  · intro u hu
    have h := (abs_le.mp (star_form c (by omega) hp3 hw hne u hu)).1
    linarith only [h]
  · intro u
    have h := (abs_le.mp (residual c late hp paid hw h4 hne u u)).1
    rw [←sq] at h
    linarith only [h]

end Sarkozy.RecordInduction.UpperPrime.RootFrame.HistoricalGrid
