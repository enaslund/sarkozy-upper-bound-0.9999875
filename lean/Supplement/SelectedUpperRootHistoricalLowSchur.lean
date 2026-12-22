module

public import Supplement.SelectedUpperRootHistoricalLowResidual
public import Supplement.SelectedUpperRootHistoricalLowPivot
public import Supplement.SelectedUpperSectorSchur
public import Sarkozy.DLK.Basic

/-! Both published low LL20 inequalities with the refined completion price.
The normalization and both Schur tests are priced at each of the 301 starts. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.LowChamber

open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue
open Sarkozy.HistoricalHigh.LowInterpolation Sarkozy.UpperCapsPaper.StarPivot
open scoped InnerProductSpace

private theorem price_real (b : Fin 301) :
    let g := ((params (Band.original b) .root).g:ℝ)
    let B := ((params (Band.original b) .root).B:ℝ)
    0<(z b:ℝ) ∧ (epsilon b:ℝ)<1 ∧
    (rawPrice .chamber:ℝ)*(1+(featurePrice:ℝ)*(q b:ℝ))+(R b:ℝ) ≤ g*(z b:ℝ) ∧
    (R b:ℝ)+(mixed b:ℝ)^2*(q b:ℝ)*(z b:ℝ) ≤ g*(z b:ℝ) ∧ (mixed b:ℝ)^2/(1-(epsilon b:ℝ)) ≤ B := by
  obtain ⟨hz,he,ha,hd,hB⟩ := priced b
  refine ⟨?_,?_,?_,?_,?_⟩ <;> exact_mod_cast (by assumption)

private theorem g_nonneg (b : Fin 301) : 0≤((params (Band.original b) .root).g:ℝ) := by
  have h : ∀ i : Fin 301,0≤(params (Band.original i) .root).g := by decide +kernel
  exact_mod_cast h b

variable (b : Fin 301) {p : ℕ} [Fact p.Prime] (hp : Band.start b ≤ p) (paid : HistoricalGrid.Paid .chamber)
  (hp3 : p%4=3) (W : Target.Weil) (M : Target.MovingRoot) (F : Target.FourCycle)
  (hne : (injLabellings (ZMod p) (physical .chamber).G).Nonempty)

include hp paid hp3 W M F in
theorem mixed_form (v : Space .chamber p) (hv : ⟪v,cutOne (physical .chamber) hne⟫_ℝ=0) :
    |⟪v,cutOp (physical .chamber) hne (cutOne (physical .chamber) hne)⟫_ℝ| ≤ ((mixed b:ℝ)*rp p)*‖v‖ := by
  let D := physical .chamber
  let e := cutOne D hne
  let H := l2Map (D.halfLaw hne) (star .chamber p)
  have hl := (floor b).trans hp
  have hp2 : p≠2 := by unfold firstBand at hl; omega
  have hw := weilBound_of_target W p hp2
  have h4 := DLK.fourCycleBound (p:=p) F hp2
  have hz := (price_real b).1
  have hZ := normalizer b hp paid hp3 hw h4 hne W M
  have hZi := inv_anti₀ hz hZ
  have hS := centered b hp hp3 W M hne
  change ‖H-⟪e,H⟫_ℝ • e‖ ≤ _ at hS
  have hs : |⟪v,starOp D hne e⟫_ℝ| ≤ (rp p*(marginal b:ℝ))*‖v‖ := by
    rw [stars_c _ hp2 hne,inner_add_right,inner_smul_right,hv,mul_zero,add_zero]
    have hc := abs_real_inner_le_norm v (H-⟪e,H⟫_ℝ • e)
    rw [inner_sub_right,inner_smul_right,show ⟪v,e⟫_ℝ=0 from hv,mul_zero,sub_zero] at hc
    exact hc.trans ((mul_le_mul_of_nonneg_left hS (norm_nonneg v)).trans_eq (mul_comm ..))
  have he := residual b hp paid hp3 hw h4 hne v e
  rw [show ‖e‖=1 from norm_cutOne D hne,mul_one] at he
  rw [Cx.cutOp_eq_K0 _ hne,inner_smul_right,abs_mul,abs_of_nonneg (inv_nonneg.mpr (hz.trans_le hZ).le),
    Cx.K0_expansion _ hne hp2,inner_sub_right,inner_add_right,inner_add_right,inner_smul_right,
    hv,mul_zero,zero_add,add_sub_assoc,←inner_sub_right]
  have herr := (abs_add_le _ _).trans (add_le_add hs he)
  apply (mul_le_mul hZi herr (abs_nonneg _) (inv_nonneg.mpr hz.le)).trans_eq
  unfold mixed
  push_cast
  ring

include hp paid hp3 W M F in
theorem upper (v : Space .chamber p) :
    ⟪v,cutOp (physical .chamber) hne v⟫_ℝ ≤ (1+((params (Band.original b) .root).B:ℝ)/p)*‖v‖^2 := by
  let D := physical .chamber
  have hl := (floor b).trans hp
  have hp2 : p≠2 := by unfold firstBand at hl; omega
  have hw := weilBound_of_target W p hp2
  have h4 := DLK.fourCycleBound (p:=p) F hp2
  obtain ⟨hz,hε,_,_,hB⟩ := price_real b
  have hZ := normalizer b hp paid hp3 hw h4 hne W M
  have hr : 0≤rp p := by unfold rp; positivity
  have hq := hr.trans (rate b hp)
  have hε0 : 0≤(epsilon b:ℝ) := by
    unfold epsilon
    push_cast
    exact div_nonneg (mul_nonneg (R_nonneg b) hq) hz.le
  have h := Layer.upper D hne (δ:=(mixed b:ℝ)*rp p) (ε:=(epsilon b:ℝ)) hε
    (mixed_form b hp paid hp3 W M F hne) (fun u huI hu => by
      rw [Cx.cutOp_eq_K0 D hne,inner_smul_right,←div_eq_inv_mul,div_le_iff₀ (hz.trans_le hZ),Cx.K0_expansion D hne hp2,
        hu,zero_smul,zero_add,inner_sub_right,inner_add_right,Layer.star_centered D hne u huI hu,zero_add,←inner_sub_right]
      have he := (abs_le.mp (residual b hp paid hp3 hw h4 hne u u)).2
      rw [mul_assoc ((R b:ℝ)*rp p),←sq] at he
      have hpz : (R b:ℝ)*rp p ≤ (epsilon b:ℝ)*Cx.Z0 D hne := calc
        _ ≤ (R b:ℝ)*(q b:ℝ) := mul_le_mul_of_nonneg_left (rate b hp) (R_nonneg b)
        _ = (epsilon b:ℝ)*(z b:ℝ) := by unfold epsilon; push_cast; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hZ hε0
      exact he.trans ((mul_le_mul_of_nonneg_right hpz (sq_nonneg ‖u‖)).trans_eq (by ring))) v
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply add_le_add_right
  rw [mul_pow,rp_sq,div_eq_mul_inv ((params (Band.original b) .root).B:ℝ)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hB (by positivity))

include hp paid hp3 W M F in
theorem lower (v : Space .chamber p) :
    -(((params (Band.original b) .root).g:ℝ)*rp p)*‖v‖^2 ≤ ⟪v,cutOp (physical .chamber) hne v⟫_ℝ := by
  let D := physical .chamber
  have hl := (floor b).trans hp
  have hp2 : p≠2 := by unfold firstBand at hl; omega
  have hw := weilBound_of_target W p hp2
  have h4 := DLK.fourCycleBound (p:=p) F hp2
  obtain ⟨hz,_,ha,hd,_⟩ := price_real b
  have hr : 0≤rp p := by unfold rp; positivity
  have hrp := (Rat.cast_nonneg (K:=ℝ)).mpr (raw_nonneg .chamber)
  apply Layer.lower_of_star_and_residual D hne hp2 (z:=(z b:ℝ)) (R:=(R b:ℝ)*rp p)
    (lam:=rp p*(rawPrice .chamber:ℝ)*(1+(featurePrice:ℝ)*rp p)) (δ:=(mixed b:ℝ)*rp p)
    hz (normalizer b hp paid hp3 hw h4 hne W M) (mul_nonneg (g_nonneg b) hr)
    (mul_nonneg (R_nonneg b) hr) _ _ _ _ (mixed_form b hp paid hp3 W M F hne) v
  · have hbd := (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (rate b hp) (Nat.cast_nonneg featurePrice)) 1) hrp) (R b:ℝ)).trans ha
    nlinarith only [mul_le_mul_of_nonneg_right hbd hr]
  · have hbd := (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rate b hp)
      (sq_nonneg (mixed b:ℝ))) hz.le) (R b:ℝ)).trans hd
    nlinarith only [mul_le_mul_of_nonneg_right hbd hr]
  · intro u hu
    have h := (abs_le.mp (star_form .chamber ((show 2^46≤firstBand by decide).trans hl) hp3 hw hne u hu)).1
    linarith only [h]
  · intro u
    have h := (abs_le.mp (residual b hp paid hp3 hw h4 hne u u)).1
    rw [mul_assoc ((R b:ℝ)*rp p),←sq] at h
    linarith only [h]

end Sarkozy.RecordInduction.UpperPrime.RootFrame.LowChamber
