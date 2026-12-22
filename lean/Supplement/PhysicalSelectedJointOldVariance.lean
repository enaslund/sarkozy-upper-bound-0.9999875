module

public import Supplement.PhysicalSelectedJointClassGain

/-! The independent-half credit of an arbitrary native variance word in terms
of its actual pre-replacement energy and its sharpest local spectral cap. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.FourierArithmetic Sarkozy.Structured
  Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport Sarkozy.FirstStagePaper
  Sarkozy.MiddleRecords Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityUpgrade
  Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.EnvelopeSteps Sarkozy.ClassInputsPaper

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices) G) d)

local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

/-- The largest local centered norm cap among the tags the word really selects. -/
noncomputable def wordSpectralCap (L : ℕ) (ω : Choice ((productionData H).CL.T L)) :=
  open Classical in if hx : (Choice.support ω).Nonempty then
    max 0 ((Choice.support ω).sup' hx (nativeWordCap U H L ω)) else 0

private theorem spectral_properties {L : ℕ} {ω : Choice ((productionData H).CL.T L)}
    (hsel : IsSelection ω) (hw : NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω) :
    let k := wordSpectralCap U H L ω
    0 ≤ k ∧ k ≤ 1/2000 ∧ ∀ b∈Choice.support ω,nativeWordCap U H L ω b ≤ k := by
  classical
  have h := (support_nonempty_iff ω).mpr hsel.1
  rw [wordSpectralCap,dite_eq_left h]
  exact ⟨le_max_left ..,max_le (by norm_num) (sup'_le _ _ fun b _ => nativeWordCap_le U H hw b),
    fun b hb => (le_sup' _ hb).trans (le_max_right ..)⟩

private theorem monomial_le_cap {J : Type} [Fintype J] [DecidableEq J] {T : J → Type} [∀ b,Fintype (T b)]
    [∀ b,DecidableEq (T b)] (π : ∀ b,T b → ChangeType → ℝ) (hn : ∀ b t e,0 ≤ π b t e)
    (S A : ℝ) (hs : ∑ b,symTotal π b ≤ S) (ha : ∑ b,skewTotal π b ≤ A) (ω : Choice T) (hω : IsSelection ω) :
    monomial π ω ≤ Real.exp S*Real.cosh A := by
  classical
  have h0 : ω∈univ.filter (fun t : Choice T => IsSelection t) := mem_filter.mpr ⟨mem_univ _,hω⟩
  have h1 := single_le_sum (s:=univ.filter (fun t : Choice T => IsSelection t)) (f:=monomial π)
    (fun t _ => monomial_nonneg hn t) h0
  have h2 := sum_monomial_selections_le hn
  have h3 := TheoremC.exp_mul_cosh_le_of_le hs (sum_nonneg fun b _ => sum_nonneg fun t _ => hn b t .skew) ha
  exact h1.trans (h2.trans ((sub_le_self _ zero_le_one).trans h3))

/-- A bound for the price of any selected word uniform in the number of tail
atoms. The price of a completed class is used only in the vanishing error. -/
theorem cooked_monomial_cap (L : ℕ) (ω : Choice ((productionData H).CL.T L)) (hsel : IsSelection ω) :
    monomial ((productionData H).CL.π L) ω ≤
      Real.exp (productionData H).CL.S*Real.cosh (productionData H).CL.A := by
  let D := productionData H
  exact monomial_le_cap (D.CL.π L) (fun b t e => mul_nonneg (D.CL.πt_nonneg L b t e) (D.selectionFactor_nonneg L b))
    D.CL.S D.CL.A (D.CL.S_total L) (D.CL.A_total L) ω hsel

/-- The comparison credit before the Gram error. Both the old graph law and
the centered spectral coefficient correspond to the actual selected tag. -/
noncomputable def oldVarianceCredit (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) :=
  let D := productionData H
  let k := wordSpectralCap U H L ω
  let raw := monomial (D.CL.πt L) ω
  let cooked := monomial (D.CL.π L) ω
  (raw*nativeOldEnergy U H L B (Choice.support ω) ω -
    k*((1+scaleU blockScale M₀ Qc stageTau L)*D.Y L B)*cooked)/(1-k)

private theorem restore_algebra {o Y C u k p raw : ℝ} (hy : Y≠0) (hc : C≠0) (hk : 1-k≠0) (hp : p=raw*C) :
    (gainBar (o/Y) C k-(0+k*u)/(1-k))*p*Y=(raw*o-k*((1+u)*Y)*p)/(1-k) := by
  rw [hp,gainBar]
  field_simp
  ring

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 1024 in
set_option linter.constructorNameAsVariable false in
/-- Restoration from the emitted old law to the product of its actual halves.
This statement costs only a uniform density-linear error, even when the
selection prices become arbitrarily small. -/
theorem physical_old_variance_credit :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ ω : Choice ((productionData H).CL.T L),IsSelection ω →
      NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω →
      let D := productionData H
      oldVarianceCredit U H L B ω ≤
        monomial (D.CL.πt L) ω*varJ0 D L B ω (envM D L ω)+remainder c L B) := by
  classical
  obtain ⟨c,hc,ht⟩ := nativeClassGain U H
  let D := productionData H
  let cap := Real.exp D.CL.S*Real.cosh D.CL.A
  have hcap : 0 ≤ cap := mul_nonneg (Real.exp_nonneg _) (Real.cosh_pos _).le
  refine ⟨cap*c,mul_nonneg hcap hc,?_⟩
  filter_upwards [ht,eventually_ge_atTop 1] with L hL Lpos
  intro C₀ hC₀ hi B hB hY ω hsel hw D₀
  let Y := D.Y L B
  let X := Choice.support ω
  let o := nativeOldEnergy U H L B X ω
  let cx := selProd D L ω
  let k := wordSpectralCap U H L ω
  let raw := monomial (D.CL.πt L) ω
  let p := monomial (D.CL.π L) ω
  have hy := Param.counterexample_pos params (Y:=(productionData H).Y) hC₀ (L:=L) (A:=B) hY
  have hcx : 1 ≤ cx := by
    calc (1:ℝ) = ∏ _b∈X,(1:ℝ) := by simp
         _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one) (fun b _ => D.one_le_selectionFactor (by norm_num [decay]) L b)
  obtain ⟨hk,hk',hkb⟩ := spectral_properties U H hsel hw
  have hk1 : k<1 := hk'.trans_lt (by norm_num)
  have hp : p=raw*cx := monomial_π_eq (D:=D) L ω
  have hraw : 0 ≤ raw := monomial_πt_nonneg (D:=D) L ω
  have hmul : raw ≤ cap := (le_mul_of_one_le_right hraw hcx).trans (hp ▸ cooked_monomial_cap U H L ω hsel)
  have he : ∀ t∈({ω} : Finset (Choice (D.CL.T L))),t=ω := fun _ ht => mem_singleton.mp ht
  have hr := hL C₀ hC₀ hi B hB hY {ω} X (singleton_nonempty _) (fun t ht => he t ht ▸ ⟨hsel,hw,rfl⟩)
    raw k cx (o/Y) 0 (fun t ht => he t ht ▸ rfl) hk hk1 (fun t ht => he t ht ▸ hkb) le_rfl le_rfl
    (by simp only [sub_zero,card_singleton,Nat.cast_one,mul_one,sum_singleton];exact (div_mul_cancel₀ o hy.ne').le)
  simp only [sum_singleton,card_singleton,Nat.cast_one,one_mul] at hr
  change (gainBar (o/Y) cx k-(0+k*scaleU blockScale M₀ Qc stageTau L)/(1-k))*p*Y-
    raw*(k/(1-k))*(c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) ≤ _ at hr
  rw [restore_algebra hy.ne' (zero_lt_one.trans_le hcx).ne' (sub_ne_zero.mpr hk1.ne') hp] at hr
  have hn : 0 ≤ k/(1-k) := div_nonneg hk (sub_pos.mpr hk1).le
  have hfrac : k/(1-k) ≤ 1 := (div_le_one (sub_pos.mpr hk1)).mpr (by linarith only [hk'])
  have hcoef : raw*(k/(1-k)) ≤ cap := (mul_le_of_le_one_right hraw hfrac).trans hmul
  have ha : (L:ℝ)^(-(1/250:ℝ)) ≤ (L:ℝ)^(-cancellationDecay) := Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast Lpos) (by norm_num [cancellationDecay])
  have hprice : raw*(k/(1-k))*(c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) ≤ remainder (cap*c) L B := by
    have hδ := Real.rpow_nonneg (Nat.cast_nonneg L) (-(1/250:ℝ))
    have hα := density_nonneg (blockScale*L) B
    calc _ ≤ cap*(c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) := mul_le_mul_of_nonneg_right hcoef (mul_nonneg (mul_nonneg hc hδ) hα)
         _ = (cap*c)*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (mul_nonneg hcap hc)) hα
  exact (sub_le_iff_le_add.mp hr).trans (add_le_add le_rfl hprice)

end Sarkozy.RecordInduction.Selected.Repair
