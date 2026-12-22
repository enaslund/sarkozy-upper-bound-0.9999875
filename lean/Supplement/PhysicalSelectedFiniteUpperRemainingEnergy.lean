module

public import Supplement.PhysicalSelectedFiniteUpperGramResidual
import all Supplement.PhysicalSelectedFiniteUpperAllocation

/-! A first-failure criterion after charging the nonempty finite upper words.
The base uses the comparison and both means with the upper changes removed.
The two other terms are sums of positive physical comparison energies. -/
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

noncomputable def remainingEnergy (L : ℕ) (B : Finset ℤ) :=
  63*(energyFirst (D).FS.lam Fₗ L B-baseEnergy H .comparison L B) -
    (baseEnergy H .left L B+baseEnergy H .right L B)/2 +
    63*((uncreditedRawCost U g H true L B+uncreditedRawCost U g H false L B)/2+
      excessCost U g H L B ((D).GB.N L))

/-- This sufficient inequality contains no unpriced upper mean or raw
comparison Gram error. The base comparison and two positive sums are
priced together at the same first failure. -/
def RemainingEnergyBound (allowance : ℝ) : Prop :=
  ∃ ε : ℕ → ℝ,Tendsto ε atTop (𝓝 0) ∧ ∃ c : ℝ,0≤c ∧
    Param.AtCounterexamples params (D).Y fun L B =>
      remainingEnergy U g H L B ≤ (allowance+ε L)*(D).Y L B+remainder c L B

theorem jointBound_of_remainingEnergy (bmor : Target.BMOR) (anchor : StagePrice.AnchorCharges) (price : ℝ)
    (paid : RemainingEnergyBound U g H (64*price-1-2.038462213723)) :
    JointBound (D) price := by
  obtain ⟨ε,hε,c,hc,paid⟩ := paid
  obtain ⟨c₀,c₁,h₀,h₁,upper⟩ := signed_after_gram U g H bmor anchor
  have hscale := (tendsto_scaleU_stage (M0:=M₀) (Qcl:=Qc) (by norm_num [blockScale] : 1≤blockScale)).mul_const (2.038462213723:ℝ)
  refine ⟨fun L => ε L+scaleU blockScale M₀ Qc stageTau L*2.038462213723,?_,
    c+c₁+2.038462213723*c₀,by positivity,?_⟩
  · simpa only [zero_mul,add_zero] using hε.add hscale
  filter_upwards [paid,upper,eventually_ge_atTop 1] with L hp hu hL
  intro C hC hi B hB hY
  have hr := hp C hC hi B hB hY
  have ql := hu C hC hi B hB hY true
  have qr := hu C hC hi B hB hY false
  have whole := decompose U (sideInputs hW A g) H L B
  have pow_le : (L:ℝ)^(-(1/250:ℝ)) ≤ (L:ℝ)^(-cancellationDecay) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hL) (by norm_num [cancellationDecay])
  have err : 2.038462213723*(c₀*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) ≤ remainder (2.038462213723*c₀) L B := by
    unfold remainder
    calc
      _ = ((2.038462213723:ℝ)*c₀*(L:ℝ)^(-(1/250:ℝ)))*density (blockScale*L) B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pow_le (mul_nonneg (by norm_num) h₀)) (density_nonneg _ B)
  rw [show Fintype.card Chamber=6 from by decide]
  norm_num only [Nat.reducePow,Nat.cast_ofNat,Nat.reduceSub]
  rw [whole,JointClosing.remainder_add,JointClosing.remainder_add]
  change -63*changedEnergy H .comparison L B-changedEnergy H .left L B ≤ _ at ql
  change -63*changedEnergy H .comparison L B-changedEnergy H .right L B ≤ _ at qr
  unfold remainingEnergy at hr
  linarith only [hr,ql,qr,err]

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
