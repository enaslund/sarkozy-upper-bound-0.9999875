module

public import Supplement.PhysicalSelectedJointSingletonAllocation

/-! Finite aggregation of numerical old-energy estimates on the native
variance words. A uniform error is charged only on eligible middle words. -/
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

/-- The physical variance contributions with a chosen upper price on each
native word, retaining its signed alternative on support of size at least two. -/
noncomputable def estimatedVarianceLoss (L : ℕ) (B : Finset ℤ) (price : Choice ((productionData H).CL.T L) → ℝ) : ℝ :=
  open Classical in ∑ ω ∈ univ.filter (fun ω : Choice ((productionData H).CL.T L) => IsSelection ω),
    let raw := -term ((productionData H).FS.lam L) ((productionData H).CL.ζ L) (Fₗ L B) ω
    if ω∈oneBlockVarianceWords U H L then price ω else
      if NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω then min raw (price ω) else raw

/-- The explicit fold or matching price at every singleton, and the
pre-replacement variance price elsewhere. -/
noncomputable def singletonWordEstimate (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) : ℝ :=
  if (Choice.support ω).card=1 then variancePriceAt U H L B ω (singletonOldLower U H L B ω) else pricedVarianceWord U H L B ω

private theorem partial_min {a b c e : ℝ} (he : 0≤e) (h : a≤b+e) : min c a ≤ min c b+e := by
  by_cases hb : c≤b
  · rw [min_eq_left hb];exact (min_le_left ..).trans (le_add_of_nonneg_right he)
  · rw [min_eq_right (le_of_not_ge hb)];exact (min_le_right ..).trans h

private theorem estimate_sum {T : Type} [Fintype T] [DecidableEq T] (p q : T → Prop) [DecidablePred p] [DecidablePred q]
    (W : Finset T) (hw : ∀ t∈W,q t) (r f g : T → ℝ) {e : ℝ} (he : 0≤e)
    (hg : ∀ t,p t → q t → f t ≤ g t+e) (n : ℕ) (hn : ∀ X : Finset T,(∀ t∈X,q t) → X.card ≤ n) :
    (∑ t∈univ.filter p,if t∈W then f t else if q t then min (r t) (f t) else r t) ≤
      (∑ t∈univ.filter p,if t∈W then g t else if q t then min (r t) (g t) else r t)+(n:ℝ)*e := by
  let S := univ.filter p
  have h (t) (ht : t∈S) : (if t∈W then f t else if q t then min (r t) (f t) else r t) ≤
      (if t∈W then g t else if q t then min (r t) (g t) else r t)+(if q t then e else 0) := by
    by_cases hW : t∈W
    · simpa only [hW,hw t hW,ite_true] using hg t (mem_filter.mp ht).2 (hw t hW)
    by_cases hq : q t
    · simpa only [hW,ite_false,hq,ite_true] using partial_min (c:=r t) he (hg t (mem_filter.mp ht).2 hq)
    · simp only [hW,hq,ite_false,add_zero,le_rfl]
  have hsum := sum_le_sum h
  rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul] at hsum
  have hf : ((S.filter q).card:ℝ) ≤ n := Nat.cast_le.mpr (hn (S.filter q) fun _ h => (mem_filter.mp h).2)
  exact hsum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hf he))

/-- Replacing the exact old-energy credit by the proved explicit price on
any native words costs only a uniform density-linear error. -/
theorem pricedVarianceLoss_le_estimate (price : ∀ L,Finset ℤ → Choice ((productionData H).CL.T L) → ℝ)
    (hb : ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ ω : Choice ((productionData H).CL.T L),IsSelection ω → NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω →
        pricedVarianceWord U H L B ω ≤ price L B ω+remainder c L B)) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      pricedVarianceLoss U H L B ≤ estimatedVarianceLoss U H L B (price L B)+remainder c L B) := by
  classical
  obtain ⟨c,hc,ht⟩ := hb
  let n := prefixChoiceCount (hMR:=hMR) (hFour:=hFour) U
  refine ⟨(n:ℝ)*c,mul_nonneg (Nat.cast_nonneg _) hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY
  let D := productionData H
  let r (ω : Choice (D.CL.T L)) := -term (D.FS.lam L) (D.CL.ζ L) (Fₗ L B) ω
  let q (ω : Choice (D.CL.T L)) := NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω
  let _ : DecidablePred q := fun _ => Classical.propDecidable _
  have he : 0 ≤ remainder c L B := mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  have hsum := estimate_sum (T:=Choice (D.CL.T L)) IsSelection q (oneBlockVarianceWords U H L)
    (oneBlockVarianceFilter U H L).property r (pricedVarianceWord U H L B) (price L B) he
    (hL C hC hi B hB hY) n (native_word_count U H L)
  have hr : (n:ℝ)*remainder c L B=remainder ((n:ℝ)*c) L B := by unfold remainder;ring
  rw [hr] at hsum
  exact hsum

/-- Every true degree-one native energy has been replaced by its numerical
price in the accumulated variance loss. -/
theorem estimated_singleton_loss (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      pricedVarianceLoss U H L B ≤ estimatedVarianceLoss U H L B (singletonWordEstimate U H L B)+remainder c L B) := by
  apply pricedVarianceLoss_le_estimate
  obtain ⟨c,hc,ht⟩ := pricedVarianceWord_le_singleton U H ao roots
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY ω hsel hw
  by_cases hs : (Choice.support ω).card=1
  · simpa only [singletonWordEstimate,hs,ite_true] using hL C hC hi B hB hY ω hw hs hsel
  · rw [singletonWordEstimate,ite_eq_right hs]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _))

/-- The signed allocation at a specified upper bound on total variance loss. -/
def VarianceAllocationWithLoss (loss : ℕ → Finset ℤ → ℝ)
    (credit : Bool → ℕ → Finset ℤ → ℝ) (h : ℝ) : Prop :=
  ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ ∃ c : ℝ,0 ≤ c ∧
    Param.AtCounterexamples params (productionData H).Y fun L B =>
      63*loss L B-(credit true L B+credit false L B)/2+
        (1+scaleU blockScale M₀ Qc stageTau L)*retainedBackgroundPrice H L*(productionData H).Y L B ≤
        (64*h+e L)*(productionData H).Y L B+remainder c L B

/-- The allocation using any explicit upper word price and either available mean credit. -/
def EstimatedVarianceAllocation (price : ∀ L,Finset ℤ → Choice ((productionData H).CL.T L) → ℝ)
    (credit : Bool → ℕ → Finset ℤ → ℝ) (h : ℝ) : Prop :=
  VarianceAllocationWithLoss U H (fun L B => estimatedVarianceLoss U H L B (price L B)) credit h

private theorem absorb_estimate {x y z t v r e : ℝ} (hx : x≤y+e) (h : 63*y-z+t≤v+r) :
    63*x-z+t≤v+(r+63*e) := by linarith

theorem pricedVarianceAllocation_of_loss (loss : ℕ → Finset ℤ → ℝ)
    (credit : Bool → ℕ → Finset ℤ → ℝ) {h : ℝ} (hb : VarianceAllocationWithLoss U H loss credit h)
    (hc : ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      pricedVarianceLoss U H L B ≤ loss L B+remainder c L B)) :
    PricedVarianceAllocation U H credit h := by
  obtain ⟨u,hu,c,hc₀,ht⟩ := hb
  obtain ⟨d,hd,hs⟩ := hc
  refine ⟨u,hu,c+63*d,add_nonneg hc₀ (mul_nonneg (by norm_num) hd),?_⟩
  filter_upwards [ht,hs] with L hL hS
  intro C hC hi B hB hY
  have he : remainder c L B+63*remainder d L B=remainder (c+63*d) L B := by unfold remainder;ring
  rw [←he]
  exact absorb_estimate (hS C hC hi B hB hY) (hL C hC hi B hB hY)

theorem pricedVarianceAllocation_of_estimated (price : ∀ L,Finset ℤ → Choice ((productionData H).CL.T L) → ℝ)
    (credit : Bool → ℕ → Finset ℤ → ℝ) {h : ℝ} (hb : EstimatedVarianceAllocation U H price credit h)
    (hc : ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      pricedVarianceLoss U H L B ≤ estimatedVarianceLoss U H L B (price L B)+remainder c L B)) :
    PricedVarianceAllocation U H credit h := by
  exact pricedVarianceAllocation_of_loss U H _ _ hb hc

section Final

variable (g : FoldGrams hW A)
local notation "Native" => signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)
variable (K : ComplementBounds (prefixOnly (blockRefinement (refinementOfMiddle
  (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
  (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g))))) d)

def SingletonVarianceBlockBound (h : ℝ) : Prop :=
  let P := transferSingletonBounds U g (blockRefinement_middle Native) K
  EstimatedVarianceAllocation U P (singletonWordEstimate U P) (matchingMeanCredit U g P) h

theorem pricedVarianceBlockBound_of_singleton (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows)
    {h : ℝ} (hb : SingletonVarianceBlockBound U g K h) : PricedVarianceBlockBound U g K h := by
  let P := transferSingletonBounds U g (blockRefinement_middle Native) K
  exact pricedVarianceAllocation_of_estimated U P _ _ hb (estimated_singleton_loss U P ao roots)

end Final
end Sarkozy.RecordInduction.Selected.Repair
