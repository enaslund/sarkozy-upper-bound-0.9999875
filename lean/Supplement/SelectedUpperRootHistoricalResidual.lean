module

public import Supplement.SelectedUpperRootHistoricalGrid
public import Supplement.SelectedUpperRootHistoricalCollisionPrice

/-! Certified high-grid nonstars and the true weighted coincidence operator
control the residual and the normalization of both full physical cuts. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.HistoricalGrid

open Finset Sarkozy.UpperCapsPaper.StarPivot Sarkozy.InfluenceGlue Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.Extraction
open scoped InnerProductSpace

variable (c : Cut) (late : Stage) {p : ℕ} [Fact p.Prime]
  (hp : floor late ≤ p) (paid : Paid c) (hw : WeilBound (ZMod p)) (h4 : FourCycleBound p)
  (hne : (injLabellings (ZMod p) (physical c).G).Nonempty)

/-- Rounded quadratic, cubic, and quartic prices at the five active archive points. -/
private def coef (c : Cut) (s : Stage) (k : ℕ) : ℕ :=
  let (a,b,d) := match c,s with
    | .chamber,.s52 | .chamber,.s53 => (7730255028,714035130291381362,149704370823332762609554)
    | .chamber,.s54 | .chamber,.s55 => (7682489659,615522038517225074,127505978121755685955460)
    | .chamber,.s56 | .chamber,.s57 => (7658915392,571969321266094482,117609363738253356260443)
    | .chamber,.s58 => (7647202638,551491796297044493,112939265595388768413285)
    | .chamber,.s60 | .chamber,.s64 => (7641364529,541562903640724236,110671104583824904558975)
    | .layer,.s52 | .layer,.s53 => (4884067590,689689157962293480,232052673185522425147039)
    | .layer,.s54 | .layer,.s55 => (4854693619,615774585334042758,205558151543730596883490)
    | .layer,.s56 | .layer,.s57 => (4840088852,582096720171360769,193436743445980228705815)
    | .layer,.s58 => (4832806883,566025694390733451,187639991116548085644416)
    | .layer,.s60 | .layer,.s64 => (4829170985,558175957453851410,184805512430397839913667)
  if k=2 then a else if k=3 then b else if k=4 then d else 0

private theorem coef_eq : ∀ i : Fin 3, Sarkozy.HistoricalHigh.upper (histCut c) (anchorIndex late) (i.val+2)=coef c late (i.val+2) := by
  cases c <;> cases late <;> decide +kernel

private def normPoly {K : Type*} [Semiring K] (r : K) : K :=
  (coef c late 2:K)*r + (coef c late 3:K)*r^2 + (coef c late 4:K)*r^3

private theorem poly_factor (r : ℝ) :
    Sarkozy.HistoricalHigh.polynomial (histCut c) (anchorIndex late) r = normPoly c late r*r := by
  have expand (a : ℕ → ℝ) : (∑ k ∈ ({2,3,4}:Finset ℕ), a k*r^k) =
      (a 2*r+a 3*r^2+a 4*r^3)*r := by
    norm_num
    ring
  have he := expand (fun k => (Sarkozy.HistoricalHigh.upper (histCut c) (anchorIndex late) k:ℝ))
  have h2 : Sarkozy.HistoricalHigh.upper (histCut c) (anchorIndex late) 2=coef c late 2 := coef_eq c late 0
  have h3 : Sarkozy.HistoricalHigh.upper (histCut c) (anchorIndex late) 3=coef c late 3 := coef_eq c late 1
  have h4' : Sarkozy.HistoricalHigh.upper (histCut c) (anchorIndex late) 4=coef c late 4 := coef_eq c late 2
  change Sarkozy.HistoricalHigh.polynomial (histCut c) (anchorIndex late) r =
    ((Sarkozy.HistoricalHigh.upper (histCut c) (anchorIndex late) 2:ℝ)*r+(_ : ℝ)*r^2+(_ : ℝ)*r^3)*r at he
  rw [h2,h3,h4'] at he
  exact he

include hp paid hw h4 in
theorem nonstar_norm : ‖LinearMap.toContinuousLinearMap (Cx.nsOp (physical c) hne)‖ ≤
    Sarkozy.HistoricalHigh.polynomial (histCut c) (anchorIndex late) (rp p) := by
  obtain ⟨mid,low,high,span,order,_,hhi⟩ := paid
  have hQ : Sarkozy.HistoricalHigh.anchor (anchorIndex late) ≤ p :=
    (show Sarkozy.HistoricalHigh.anchor (anchorIndex late) ≤ floor late by cases late <;> decide +kernel).trans hp
  cases c
  · exact (Sarkozy.HistoricalHigh.high_of_gap span order (anchorIndex late) (hhi (anchorIndex late)) hw h4 hQ hne).1
  · exact (Sarkozy.HistoricalHigh.high_of_gap span order (anchorIndex late) (hhi (anchorIndex late)) hw h4 hQ hne).1

include hp paid hw h4 in
theorem residual (v u : Space c p) :
    |⟪v,Cx.nsOp (physical c) hne u-Cx.collOp (physical c) hne u⟫_ℝ| ≤
      ((R c late:ℝ)*rp p)*(‖v‖*‖u‖) := by
  have h60 := (floor52 late).trans hp
  have hn := ((LinearMap.toContinuousLinearMap (Cx.nsOp (physical c) hne)).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (nonstar_norm c late hp paid hw h4 hne) (norm_nonneg u))
  have hc := Coincidence.Ordered.operator c h60 hw hne u
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hs := rate late hp
  have hq : normPoly c late (scale late:ℚ)⁻¹+136000000*(scale late:ℚ)⁻¹ ≤ (R c late:ℚ) := by
    cases c <;> cases late <;> decide +kernel
  have hz := (Rat.cast_le (K:=ℝ)).mpr hq
  unfold normPoly at hz
  push_cast at hz
  have hn' : normPoly c late (rp p) ≤ normPoly c late (scale late:ℝ)⁻¹ := by unfold normPoly; gcongr
  have hprice := (add_le_add hn' (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤136000000))).trans hz
  have hsum : Sarkozy.HistoricalHigh.polynomial (histCut c) (anchorIndex late) (rp p) + 136000000/(p:ℝ) ≤ (R c late:ℝ)*rp p := by
    rw [poly_factor,div_eq_mul_inv,←rp_sq]
    nlinarith only [mul_le_mul_of_nonneg_right hprice hr]
  have he := (norm_sub_le _ _).trans (add_le_add hn hc)
  rw [←add_mul] at he
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg u))) (norm_nonneg v)).trans_eq (by ring))

include hp paid hw h4 in
theorem normalizer (hp3 : p%4=3) (W : Target.Weil) (M : Target.MovingRoot) : (99999/100000:ℝ) ≤ Cx.Z0 (physical c) hne := by
  let e := cutOne (physical c) hne
  have hu : ‖e‖=1 := norm_cutOne (physical c) hne
  have hh : ⟪e,e⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
  have h60 := (floor52 late).trans hp
  have he := residual c late hp paid hw h4 hne e e
  rw [inner_sub_right,hu,mul_one,mul_one] at he
  have hs := absolute_mean c (show firstBand ≤ p from (show firstBand ≤ 2^52 by decide +kernel).trans h60) hp3 W M hne
  change |⟪e,l2Map ((physical c).halfLaw hne) (star c p)⟫_ℝ| ≤ _ at hs
  have h := Cx.inner_K0_one (physical c) hne
  rw [Cx.K0_expansion (physical c) hne (by omega),stars_c (physical c) (by omega) hne] at h
  change ⟪e, ⟪e,e⟫_ℝ • e + (l2Map ((physical c).halfLaw hne) (star c p)+_ • e)+_ - _⟫_ℝ=_ at h
  rw [hh,one_smul,inner_sub_right,inner_add_right,inner_add_right,inner_add_right,inner_smul_right,hh,mul_one] at h
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have rt := rate late hp
  have hzq : 2*(meanPrice c:ℚ)*(scale late:ℚ)⁻¹^2+R c late*(scale late:ℚ)⁻¹ ≤ 1/100000 := by
    cases c <;> cases late <;> decide +kernel
  have hz := (Rat.cast_le (K:=ℝ)).mpr hzq
  push_cast at hz
  have hsum : 2*(meanPrice c:ℝ)*(rp p)^2+(R c late:ℝ)*rp p ≤ 1/100000 :=
    (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr rt _) (by positivity))
      (mul_le_mul_of_nonneg_left rt (R_nonneg c late))).trans hz
  nlinarith only [h,(abs_le.mp hs).1,(abs_le.mp he).1,hsum]

end Sarkozy.RecordInduction.UpperPrime.RootFrame.HistoricalGrid
