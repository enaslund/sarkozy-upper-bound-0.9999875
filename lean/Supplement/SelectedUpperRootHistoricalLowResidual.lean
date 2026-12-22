module

public import Supplement.SelectedUpperRootHistoricalLowData

/-! The LL20 nonstar and coincidence operators, together with the signed
mean, control the normalized residual throughout the 301 lower bands. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.LowChamber

open Finset Sarkozy.UpperCapsPaper.StarPivot Sarkozy.InfluenceGlue Sarkozy.SpectralC Sarkozy.SpectralD
  Sarkozy.Spectral Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK
open Sarkozy.HistoricalHigh.LowInterpolation Coincidence.Ordered
open scoped InnerProductSpace

variable (b : Fin 301) {p : ℕ} [Fact p.Prime] (hp : Band.start b ≤ p) (paid : HistoricalGrid.Paid .chamber)
  (hp3 : p%4=3) (hw : WeilBound (ZMod p)) (h4 : FourCycleBound p)
  (hne : (injLabellings (ZMod p) (physical .chamber).G).Nonempty)

include hp paid hw h4 in
theorem nonstar_norm : ‖LinearMap.toContinuousLinearMap (Cx.nsOp (physical .chamber) hne)‖ ≤
    Band.poly .ll20 b (rp p)/(Sharp.divisor .ll20 b:ℝ) := by
  obtain ⟨_,_,_,span,order,lo,_⟩ := paid
  have h := (Sharp.band_norm span order lo b hw h4 hp hne).1
  exact h.trans (div_le_div_of_nonneg_left (by unfold Band.poly; positivity)
    (Sharp.divisor_pos .ll20 b) (Sharp.divisor_le .ll20 b))

include hp paid hp3 hw h4 in
theorem residual (v u : Space .chamber p) :
    |⟪v,Cx.nsOp (physical .chamber) hne u-Cx.collOp (physical .chamber) hne u⟫_ℝ| ≤
      ((R b:ℝ)*rp p)*‖v‖*‖u‖ := by
  have hs := rate b hp
  have hr : 0≤rp p := by unfold rp; positivity
  have hq := hr.trans hs
  have h47 : 2^47≤p := (show 2^47≤firstBand by decide).trans ((floor b).trans hp)
  have hprice := count_price b
  have hc := Low.operator .chamber (q b) hs hprice.1 h47 hp3 hw hne u
  have hn := (LinearMap.toContinuousLinearMap (Cx.nsOp (physical .chamber) hne)).le_opNorm u
  have hn := hn.trans (mul_le_mul_of_nonneg_right (nonstar_norm b hp paid hw h4 hne) (norm_nonneg u))
  have hC : 0≤(Low.coeff .chamber (q b):ℝ) := by
    have h0 := Low.product_nonneg .chamber (q b) hs 0
    have h1 := Low.product_nonneg .chamber (q b) hs 1
    have h2 := Low.full_nonneg (q b)
    have hD := (Low.lint .chamber (q b) hs hprice.1).1
    unfold Low.coeff
    push_cast
    positivity
  have hcq := (Rat.cast_le (K:=ℝ)).mpr hprice.2
  unfold unitPoly at hcq
  push_cast at hcq
  have hpoly : unitPoly b (rp p) ≤ unitPoly b (q b:ℝ) := by unfold unitPoly; gcongr
  have hsum : Band.poly .ll20 b (rp p)/(Sharp.divisor .ll20 b:ℝ)+(Low.coeff .chamber (q b):ℝ)/p ≤
      (R b:ℝ)*rp p := by
    have ht := (add_le_add (div_le_div_of_nonneg_right hpoly (Sharp.divisor_pos .ll20 b).le)
      (mul_le_mul_of_nonneg_left hs hC)).trans hcq
    rw [poly_eq,div_eq_mul_inv (Low.coeff .chamber (q b):ℝ),←rp_sq]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right ht hr)
  have he := (norm_sub_le _ _).trans (add_le_add hn hc)
  rw [←add_mul] at he
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg u))) (norm_nonneg v)).trans_eq (by ring))

include hp paid hp3 hw h4 in
set_option maxRecDepth 12000 in
theorem normalizer (W : Target.Weil) (M : Target.MovingRoot) : (z b:ℝ) ≤ Cx.Z0 (physical .chamber) hne := by
  let c : Cut := .chamber
  let e := cutOne (physical c) hne
  have hu : ‖e‖=1 := norm_cutOne (physical c) hne
  have hh : ⟪e,e⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
  have hp0 := (floor b).trans hp
  have hp2 : p≠2 := by unfold firstBand at hp0; omega
  have he := residual b hp paid hp3 hw h4 hne e e
  rw [inner_sub_right,hu,mul_one,mul_one] at he
  have hs := HistoricalGrid.absolute_mean c hp0 hp3 W M hne
  change |⟪e,l2Map ((physical c).halfLaw hne) (star c p)⟫_ℝ| ≤ _ at hs
  have h := Cx.inner_K0_one (physical c) hne
  rw [Cx.K0_expansion (physical c) hne hp2,stars_c (physical c) hp2 hne] at h
  change ⟪e, ⟪e,e⟫_ℝ • e + (l2Map ((physical c).halfLaw hne) (star c p)+_ • e)+_ - _⟫_ℝ=_ at h
  rw [hh,one_smul,inner_sub_right,inner_add_right,inner_add_right,inner_add_right,inner_smul_right,hh,mul_one] at h
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have rt := rate b hp
  have hsum := add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr rt 2)
    (show 0≤2*(HistoricalGrid.meanPrice c:ℝ) by positivity)) (mul_le_mul_of_nonneg_left rt (R_nonneg b))
  unfold z
  push_cast
  change _ ≤ Cx.Z0 (physical c) hne
  change |⟪e,Cx.nsOp (physical c) hne e⟫_ℝ-⟪e,Cx.collOp (physical c) hne e⟫_ℝ| ≤ _ at he
  change 1-2*(HistoricalGrid.meanPrice c:ℝ)*(q b:ℝ)^2-(R b:ℝ)*(q b:ℝ) ≤ _
  nlinarith only [h,(abs_le.mp hs).1,(abs_le.mp he).1,hsum]

end Sarkozy.RecordInduction.UpperPrime.RootFrame.LowChamber
