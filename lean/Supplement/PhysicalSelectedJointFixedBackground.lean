module

public import Supplement.PhysicalSelectedJointSeparatedAllocation
public import Supplement.PhysicalProductionUpperFamily

/-! The background retained by the signed comparison is independent of scale.
Only the fixed middle and upper block atoms contribute to its product. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.BracketEnergy
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.IndexSupport Sarkozy.Comparison Sarkozy.DensityFibre Sarkozy.RecordInduction.Production
  Sarkozy.RecordExpansion Sarkozy.EnvelopesPaper ChosenMiddle
open Sarkozy.TheoremCBlock.Structured (envIncL envIncR)

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
local notation "S" => sideInputs hW A g
variable (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

private theorem fixed_increment (left : Bool) (L : ℕ) (b : Blk) :
    retainedMeanIncrement H left L (.inl (.inr b)) = retainedMeanIncrement H left 0 (.inl (.inr b)) := by
  cases hs : blockSite b with
  | inl i =>
      simp only [retainedMeanIncrement,jointSite,hs,Sum.isLeft,Option.elim,↓reduceIte]
      rw [jointCoreIncrement_eq_selected U S left L b i hs, jointCoreIncrement_eq_selected U S left 0 b i hs]
  | inr i =>
      let ub : UpperPrice.UpperBlock := ⟨i,b,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
      simp only [retainedMeanIncrement,jointSite,hs,Sum.isLeft,Option.elim]
      change intervalIncrement H left none L (upperAtom L ub) = intervalIncrement H left none 0 (upperAtom 0 ub)
      cases left <;>
        simp only [intervalIncrement,Bool.false_eq_true,↓reduceIte,(matching_upper_eq H L ub).1,
          (matching_upper_eq H L ub).2,(matching_upper_eq H 0 ub).1,(matching_upper_eq H 0 ub).2,
          wrapInc_upper_eq H L ub,wrapInc_upper_eq H 0 ub] <;> rfl

private theorem block_price_fixed (left : Bool) (L : ℕ) (b : Blk) :
    retainedMeanPrice H left L (.inl (.inr b)) = retainedMeanPrice H left 0 (.inl (.inr b)) := by
  unfold retainedMeanPrice
  rw [fixed_increment U g H left L b]
  rfl


theorem retainedBackgroundPrice_fixed (L : ℕ) : retainedBackgroundPrice H L = retainedBackgroundPrice H 0 := by
  have fixed (left : Bool) (k : ℕ) : (∏ a, (1+retainedMeanPrice H left k a)) =
      ∏ b : Blk, (1+retainedMeanPrice H left 0 (.inl (.inr b))) := by
    rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
    have clique (t) : 1+retainedMeanPrice H left k (.inl (.inl t)) = 1 := by
      change 1 + mass (0 : SlotMeasure _) * _ = 1
      rw [Sarkozy.E1Closure.mass_zero_measure,zero_mul,add_zero]
    have tail (t) : 1+retainedMeanPrice H left k (.inr t) = 1 := by
      change 1 + mass (0 : SlotMeasure _) * _ = 1
      rw [Sarkozy.E1Closure.mass_zero_measure,zero_mul,add_zero]
    simp only [clique,tail,prod_const_one,one_mul,mul_one,block_price_fixed U g H left k]
  unfold retainedBackgroundPrice
  dsimp only
  rw [fixed true L,fixed false L,fixed true 0,fixed false 0]

open scoped Topology

/-- After charging the fixed background exactly once, only signed energies and
the explicitly priced physical words remain in the comparison. -/
def FixedSignedComparison (spectral : Bool) (R : PhysicalComparisonRates hW) (free : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∃ c : ℝ, 0 ≤ c ∧
    Param.AtCounterexamples params (productionData H).Y fun L B =>
      63*singletonExteriorLoss U H L B -
        (physicalRemainingMean U g H spectral true L B + physicalRemainingMean U g H spectral false L B)/2 ≤
      63*(physicalGrossEnergy U g H R true L B + physicalGrossEnergy U g H R false L B)/2 +
        (free-retainedBackgroundPrice H 0+e L)*(productionData H).Y L B + remainder c L B

/-- The two estimates have identical strength. The decaying scale multiplier
of the fixed background is absorbed in the vanishing error in either direction. -/
theorem physicalSignedComparison_iff_fixed (spectral : Bool) (R : PhysicalComparisonRates hW) (free : ℝ) :
    PhysicalSignedComparison U g H spectral R free ↔ FixedSignedComparison U g H spectral R free := by
  let u := scaleU blockScale (modulus paperPr paperH) (cliqueConstant paperM0 paperEP) stageTau
  let b := retainedBackgroundPrice H 0
  have hu : Tendsto (fun L => u L * b) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_scaleU_stage (M0:=modulus paperPr paperH)
      (Qcl:=cliqueConstant paperM0 paperEP) (by norm_num [blockScale] : 1 ≤ blockScale)).mul_const b
  constructor
  · rintro ⟨e,he,c,hc,test⟩
    refine ⟨fun L => e L-u L*b,by simpa only [sub_zero] using he.sub hu,c,hc,?_⟩
    filter_upwards [test] with L hL
    intro C hC prev B hB hY
    have h := hL C hC prev B hB hY
    rw [retainedBackgroundPrice_fixed U g H L] at h
    change _ + (1+u L)*b*(productionData H).Y L B ≤ _ at h
    change _ ≤ _ + (free-b+(e L-u L*b))*(productionData H).Y L B + remainder c L B
    linarith only [h]
  · rintro ⟨e,he,c,hc,test⟩
    refine ⟨fun L => e L+u L*b,by simpa only [add_zero] using he.add hu,c,hc,?_⟩
    filter_upwards [test] with L hL
    intro C hC prev B hB hY
    have h := hL C hC prev B hB hY
    rw [retainedBackgroundPrice_fixed U g H L]
    change _ ≤ _ + (free-b+e L)*(productionData H).Y L B + remainder c L B at h
    change _ + (1+u L)*b*(productionData H).Y L B ≤ _ + (free+(e L+u L*b))*(productionData H).Y L B + remainder c L B
    linarith only [h]

end Sarkozy.RecordInduction.Selected.Repair
