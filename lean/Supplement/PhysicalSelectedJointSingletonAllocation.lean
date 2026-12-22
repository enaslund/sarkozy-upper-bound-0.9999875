module

public import Supplement.PhysicalSelectedJointOldSingletonPrice
public import Supplement.PhysicalSelectedJointSpectralAllocation

/-! The signed comparison after replacing the old physical energy of every
mandatory singleton variance word with its numerical fold or matching price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice
  Sarkozy.OpsVariance Sarkozy.Variance Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport
  Sarkozy.FirstStagePaper Sarkozy.MiddleRecords Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityUpgrade
  Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.EnvelopeSteps Sarkozy.ClassInputsPaper ChosenMiddle
open scoped Topology

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

local notation "blocks" => paperAtomMap blockMap
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "Fₗ" => blockLift paperM0 blocks paperTail

open ChosenMiddle

set_option synthInstance.maxSize 1024

/-- The price for a single selected native row. Its finite law determines
whether the folded or polarized matching estimate applies. -/
noncomputable def singletonOldLower (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) : ℝ :=
  open Classical in (Choice.support ω).sum fun a =>
    match a with
    | .inl (.inr b) => match blockSite b with
      | .inl i => if ∃ j,nativeOldWeight U H L ω (.inl (.inr b))=oldFoldRow hW b j
        then spectralFoldPrice U H L B b i else singletonMatchingPrice U H L B b i
      | .inr _ => 0
    | _ => 0

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option linter.constructorNameAsVariable false in
/-- The numerical surrogate is a lower bound on the true pre-replacement
energy, uniformly in the chosen one-block word and in the interval. -/
theorem singletonOldLower_le (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (ω : Choice ((productionData H).CL.T L)),NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω →
        (Choice.support ω).card=1 → singletonOldLower U H L B ω ≤
        nativeOldEnergy U H L B (Choice.support ω) ω+c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) := by
  classical
  obtain ⟨c,hc,ht⟩ := physical_old_singleton_prices U H ao roots
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY ω hw hcard
  obtain ⟨a,hs⟩ := card_eq_one.mp hcard
  obtain ⟨b,i,rfl,hm,he,rows⟩ := native_old_singleton_row U H L B ω hw a hs
  rw [he]
  simp only [singletonOldLower,hs,sum_singleton,hm]
  by_cases hf : ∃ j,nativeOldWeight U H L ω (.inl (.inr b))=oldFoldRow hW b j
  · rw [ite_eq_left hf]
    obtain ⟨j,hj⟩ := hf
    rw [hj]
    exact (hL C hC hi B hB hY b i hm j).1
  · rw [ite_eq_right hf]
    obtain ⟨j,hj⟩ := rows.resolve_left hf
    rw [hj]
    exact (hL C hC hi B hB hY b i hm j).2

/-- The scalar variance price with the old energy supplied separately. -/
noncomputable def variancePriceAt (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) (o : ℝ) : ℝ :=
  let D := productionData H
  let k := wordSpectralCap U H L ω
  let x := ((1+scaleU blockScale M₀ Qc stageTau L)*D.Y L B)*monomial (D.CL.π L) ω
  x*D.B-max 0 ((monomial (D.CL.πt L) ω*o-k*x)/(1-k)-x*D.GB.Rerr)

/-- Uniform bound for the coefficient multiplying the old energy in a
selected native variance word. -/
theorem word_credit_coefficient_bounds (L : ℕ) (ω : Choice ((productionData H).CL.T L))
    (hw : NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω) (hS : IsSelection ω) :
    let D := productionData H
    let k := wordSpectralCap U H L ω
    let raw := monomial (D.CL.πt L) ω
    k<1 ∧ 0≤raw/(1-k) ∧ raw/(1-k) ≤ 2*(Real.exp D.CL.S*Real.cosh D.CL.A) := by
  classical
  intro D k raw
  let cap := Real.exp D.CL.S*Real.cosh D.CL.A
  have hcap : 0≤cap := mul_nonneg (Real.exp_nonneg _) (Real.cosh_pos _).le
  have hk : k ≤ 1/2000 := by
    have hs := (support_nonempty_iff ω).mpr hS.1
    rw [show k=wordSpectralCap U H L ω from rfl,wordSpectralCap,dite_eq_left hs]
    exact max_le (by norm_num) (sup'_le _ _ fun b _ => nativeWordCap_le U H hw b)
  have hk₁ : k<1 := hk.trans_lt (by norm_num)
  have hraw : 0 ≤ raw := monomial_πt_nonneg (D:=D) L ω
  have hcx : 1 ≤ selProd D L ω := by
    calc (1:ℝ) = ∏ _b∈Choice.support ω,(1:ℝ) := by simp
         _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one) (fun b _ => D.one_le_selectionFactor (by norm_num [decay]) L b)
  have hg : raw ≤ cap := by
    have hcooked := cooked_monomial_cap U H L ω hS
    rw [monomial_π_eq (D:=D) L ω] at hcooked
    exact (le_mul_of_one_le_right hraw hcx).trans hcooked
  have hr : raw/(1-k) ≤ 2*cap := (div_le_iff₀ (sub_pos.mpr hk₁)).mpr
    (hg.trans (by nlinarith only [mul_le_mul_of_nonneg_left hk hcap,hcap]))
  exact ⟨hk₁,div_nonneg hraw (sub_pos.mpr hk₁).le,hr⟩

private theorem price_perturb {oP o δ k γ x b e : ℝ} (ho : oP≤o+δ) (hk : k<1) (hg : 0≤γ) (hd : 0≤δ) :
    x*b-max 0 ((γ*o-k*x)/(1-k)-x*e) ≤ x*b-max 0 ((γ*oP-k*x)/(1-k)-x*e)+γ/(1-k)*δ := by
  let m := γ/(1-k)*δ
  have hm : 0 ≤ m := mul_nonneg (div_nonneg hg (sub_pos.mpr hk).le) hd
  have hc : (γ*oP-k*x)/(1-k) ≤ (γ*o-k*x)/(1-k)+m := by
    dsimp only [m]
    rw [←mul_div_right_comm,←add_div]
    exact div_le_div_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left ho hg]) (sub_pos.mpr hk).le
  have hx := max_le (add_nonneg (le_max_left 0 ((γ*o-k*x)/(1-k)-x*e)) hm)
    (show (γ*oP-k*x)/(1-k)-x*e ≤ max 0 ((γ*o-k*x)/(1-k)-x*e)+m from by
      linarith only [hc,le_max_right 0 ((γ*o-k*x)/(1-k)-x*e)])
  linarith only [hx]

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option linter.constructorNameAsVariable false in
/-- Transport a lower estimate on the old-record energy into the signed
variance word price, with one constant uniform in the support. -/
theorem pricedVarianceWord_le_of_restored
    (eligible : ∀ L,Choice ((productionData H).CL.T L) → Prop)
    (old : ∀ L,Finset ℤ → Choice ((productionData H).CL.T L) → ℝ)
    (ho : ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (ω : Choice ((productionData H).CL.T L)),NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω →
        eligible L ω → old L B ω ≤ nativeOldEnergy U H L B (Choice.support ω) ω+
          c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (ω : Choice ((productionData H).CL.T L)),NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω →
        eligible L ω → IsSelection ω → pricedVarianceWord U H L B ω ≤
        variancePriceAt U H L B ω (old L B ω)+remainder c L B) := by
  classical
  obtain ⟨c,hc,ht⟩ := ho
  let D := productionData H
  let cap := Real.exp D.CL.S*Real.cosh D.CL.A
  have hcap : 0≤cap := mul_nonneg (Real.exp_nonneg _) (Real.cosh_pos _).le
  refine ⟨2*cap*c,mul_nonneg (mul_nonneg (by norm_num) hcap) hc,?_⟩
  filter_upwards [ht,eventually_ge_atTop 1] with L hL Lpos
  intro C hC hi B hB hY ω hw hcard hS
  let k := wordSpectralCap U H L ω
  let raw := monomial (D.CL.πt L) ω
  let δ := c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  obtain ⟨hk₁,_,hr⟩ := word_credit_coefficient_bounds U H L ω hw hS
  have hraw : 0 ≤ raw := monomial_πt_nonneg (D:=D) L ω
  have hd : 0≤δ := mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  have hp := price_perturb (hL C hC hi B hB hY ω hw hcard) hk₁ hraw hd
    (x:=((1+scaleU blockScale M₀ Qc stageTau L)*D.Y L B)*monomial (D.CL.π L) ω) (b:=D.B) (e:=D.GB.Rerr)
  have ha : (L:ℝ)^(-(1/250:ℝ)) ≤ (L:ℝ)^(-cancellationDecay) := Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast Lpos) (by norm_num [cancellationDecay])
  have he : raw/(1-k)*δ ≤ remainder (2*cap*c) L B := by
    calc _ ≤ 2*cap*δ := mul_le_mul_of_nonneg_right hr hd
         _ = (2*cap*c)*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B := by dsimp [δ]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (mul_nonneg (mul_nonneg (by norm_num) hcap) hc)) (density_nonneg _ _)
  convert hp.trans (add_le_add le_rfl he) using 1
  all_goals simp only [pricedVarianceWord,oldVarianceCredit,variancePriceAt,raw,D,mul_assoc]

/-- Uniform accounting for replacing the positive half-law credit of every
one-block variance word. The coefficient is independent of the number of tail primes. -/
theorem pricedVarianceWord_le_singleton (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (ω : Choice ((productionData H).CL.T L)),NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω →
        (Choice.support ω).card=1 → IsSelection ω → pricedVarianceWord U H L B ω ≤
        variancePriceAt U H L B ω (singletonOldLower U H L B ω)+remainder c L B) := by
  exact pricedVarianceWord_le_of_restored U H (fun _ ω => (Choice.support ω).card=1)
    (singletonOldLower U H) (singletonOldLower_le U H ao roots)

end Sarkozy.RecordInduction.Selected.Repair
