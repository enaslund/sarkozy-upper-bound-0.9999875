module

public import Supplement.PhysicalSelectedFiniteUpperRemainingEnergy
public import Supplement.PhysicalSelectedFiniteUpperHigherResidual
public import Supplement.PhysicalSelectedFiniteUpperSkewExcessPublished
import all Supplement.PhysicalSelectedFiniteUpperAllocation

/-! First-failure comparison on the empty upper support after pricing all
nonempty finite-upper words at the published parameters. -/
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

noncomputable def emptyUpperEnergy (L : ℕ) (B : Finset ℤ) :=
  63*(energyFirst (D).FS.lam Fₗ L B-baseEnergy H .comparison L B) -
    (baseEnergy H .left L B+baseEnergy H .right L B)/2

def EmptyUpperBound (allowance : ℝ) : Prop :=
  ∃ ε : ℕ → ℝ,Tendsto ε atTop (𝓝 0) ∧ ∃ c : ℝ,0≤c ∧
    Param.AtCounterexamples params (D).Y fun L B =>
      emptyUpperEnergy U g H L B ≤ (allowance+ε L)*(D).Y L B+remainder c L B

/-- Suffices for any uniform price of the finite excess on
the selected laws, with both constants and the vanishing error transferred. -/
theorem energyAfterRaw_of_excess (allowance p : ℝ) (price : ∀L,excessPrice U g H L ≤ p)
    (paid : EmptyUpperBound U g H (allowance-63*p)) : EnergyAfterRawBound U g H allowance := by
  obtain ⟨ε,hε,c,hc,base⟩ := paid
  obtain ⟨d,hd,excess⟩ := excessCost_priced U g H
  have small := (tendsto_scaleU_stage (M0:=M₀) (Qcl:=Qc) (by norm_num [blockScale] : 1≤blockScale)).mul_const (63*p)
  refine ⟨fun L => ε L+scaleU blockScale M₀ Qc stageTau L*(63*p),?_,c+63*d,by positivity,?_⟩
  · simpa only [zero_mul,add_zero] using hε.add small
  filter_upwards [base,excess] with L hP hE
  intro C hC hi B hB hY
  have h := hP C hC hi B hB hY
  have z := hE C hC hi B hB hY
  have yn := mul_nonneg (add_nonneg zero_le_one (scaleU_nonneg blockScale M₀ Qc stageTau L)) (Param.counterexample_pos params hC hY).le
  have bound := mul_le_mul_of_nonneg_left (price L) yn
  have er : remainder (63*d) L B=63*remainder d L B := by unfold remainder;ring
  unfold energyAfterRaw
  unfold emptyUpperEnergy at h
  rw [JointClosing.remainder_add,er]
  linarith only [h,z,bound]

theorem afterRaw_of_emptyUpper (bmor : Target.BMOR) (anchor : StagePrice.AnchorCharges)
    (paid : EmptyUpperBound U g H 42.663983696532) : EnergyAfterRawBound U g H 43.846203266532 := by
  apply energyAfterRaw_of_excess U g H _ 0.01876539 (excessPrice_le_published U g H bmor anchor)
  rw [show (43.846203266532:ℝ)-63*0.01876539=42.663983696532 by norm_num]
  exact paid

theorem afterRaw_of_markedEmptyUpper (bmor : Target.BMOR) (anchor : StagePrice.AnchorCharges)
    (paid : EmptyUpperBound U g H 43.579842288831) : EnergyAfterRawBound U g H 43.846203266532 := by
  apply energyAfterRaw_of_excess U g H _ 0.004227952027 (excessPrice_le_marked U g H bmor anchor)
  rw [show (43.846203266532:ℝ)-63*0.004227952027=43.579842288831 by norm_num]
  exact paid

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
