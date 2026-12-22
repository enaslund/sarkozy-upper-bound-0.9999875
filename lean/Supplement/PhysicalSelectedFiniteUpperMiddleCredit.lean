module

public import Supplement.PhysicalSelectedFiniteUpperRemainingEnergy
public import Supplement.PhysicalSelectedFiniteUpperEmptyEnergy
public import Supplement.PhysicalSelectedFiniteUpperEmptyMeanBounds
public import Supplement.PhysicalSelectedRetainedOnSites
import all Supplement.PhysicalSelectedFiniteUpperAllocation

/-! The remaining signed comparison after both empty-upper means contribute
the reference energy and their retained positive tagged terms. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.MainTarget
  Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion
  Sarkozy.RecordInduction.Production Sarkozy.Variance Sarkozy.FirstStagePaper Sarkozy.MiddleRefinement
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.EnvelopeInputs Sarkozy.TheoremCBlock
  Sarkozy.BracketEnergy Sarkozy.Structured Sarkozy.DensityChain2 Sarkozy.FourierArithmetic ChosenMiddle
open Sarkozy.MiddleComparison Sarkozy.DensityChain Sarkozy.PaperFrame Sarkozy.RecordExpansion.Choice Sarkozy.IndexSupport
open Classical

set_option synthInstance.maxSize 1024
set_option maxRecDepth 16384
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1000000

local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

set_option linter.constructorNameAsVariable false

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A)
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) LedgerInputs.publishedChannels)

local notation "D" => productionData H
local notation "Fₗ" => blockLift paperM0 (paperAtomMap blockMap) paperTail
open scoped Topology

noncomputable def middleMeanCredit (left : Bool) (L : ℕ) (B : Finset ℤ) :=
  retainedOnCredit H left L B (middleSites L)

theorem middleMeanCredit_nonneg (left : Bool) (L : ℕ) (B : Finset ℤ) :
    0 ≤ middleMeanCredit U g H left L B := retainedOnCredit_nonneg H left L B _

theorem basePositiveMean_eq (left : Bool) (L : ℕ) (B : Finset ℤ) :
    basePositiveMean U g H left L B=(D).Y L B+middleMeanCredit U g H left L B := by
  unfold basePositiveMean middleMeanCredit
  apply retainedOnExpansion_of
  intro a
  by_cases h : a∈middleSites L
  · simp only [middleIncrement,ite_eq_left h]
  · simp only [middleIncrement,ite_eq_right h]

/-- Only the signed empty-upper comparison and the explicitly identified
positive tagged credits occur in this sufficient first-failure test. -/
def MiddleComparisonBound (allowance : ℝ) : Prop :=
  ∃ ε : ℕ → ℝ,Tendsto ε atTop (𝓝 0) ∧ ∃ c : ℝ,0≤c ∧
    Param.AtCounterexamples params (D).Y fun L B =>
      63*(energyFirst (D).FS.lam Fₗ L B-baseEnergy H .comparison L B) -
        (middleMeanCredit U g H true L B+middleMeanCredit U g H false L B)/2 ≤
        (allowance+ε L)*(D).Y L B+remainder c L B

theorem emptyUpper_of_middleComparison (anchor : StagePrice.AnchorCharges) (allowance : ℝ)
    (paid : MiddleComparisonBound U g H (allowance+1-0.000388904)) :
    EmptyUpperBound U g H allowance := by
  obtain ⟨ε,hε,c,hc,bound⟩ := paid
  obtain ⟨d,hd,mean⟩ := basePositiveMean_le U g H anchor
  have small := (tendsto_scaleU_stage (M0:=M₀) (Qcl:=Qc) (by norm_num [blockScale] : 1≤blockScale)).mul_const (0.000388904:ℝ)
  refine ⟨fun L => ε L+scaleU blockScale M₀ Qc stageTau L*0.000388904,?_,c+d,add_nonneg hc hd,?_⟩
  · simpa only [zero_mul,add_zero] using hε.add small
  filter_upwards [bound,mean] with L hP hM
  intro C hC hi B hB hY
  have h := hP C hC hi B hB hY
  have left := hM C hC hi B hB hY true
  have right := hM C hC hi B hB hY false
  rw [basePositiveMean_eq] at left right
  unfold emptyUpperEnergy
  change _ ≤ _+_
  rw [JointClosing.remainder_add]
  change _ ≤ baseEnergy H .left L B at left
  change _ ≤ baseEnergy H .right L B at right
  linarith only [h,left,right]

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
