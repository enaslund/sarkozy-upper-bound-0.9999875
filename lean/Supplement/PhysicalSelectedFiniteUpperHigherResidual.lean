module

public import Supplement.PhysicalSelectedFiniteUpperRemainingEnergy
public import Supplement.PhysicalSelectedFiniteUpperHigherPrice
import all Supplement.PhysicalSelectedFiniteUpperAllocation

/-! First-failure energy after paying for all raw upper comparison words with two
or more matching markings, including both Gram transfers. -/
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

noncomputable def energyAfterRaw (L : ℕ) (B : Finset ℤ) :=
  63*(energyFirst (D).FS.lam Fₗ L B-baseEnergy H .comparison L B) -
    (baseEnergy H .left L B+baseEnergy H .right L B)/2 +
    63*excessCost U g H L B ((D).GB.N L)

def EnergyAfterRawBound (allowance : ℝ) : Prop :=
  ∃ ε : ℕ → ℝ,Tendsto ε atTop (𝓝 0) ∧ ∃ c : ℝ,0≤c ∧
    Param.AtCounterexamples params (D).Y fun L B =>
      energyAfterRaw U g H L B ≤ (allowance+ε L)*(D).Y L B+remainder c L B

theorem remaining_of_higher_price (bmor : Target.BMOR) (anchor : StagePrice.AnchorCharges)
    (allowance : ℝ) (paid : EnergyAfterRawBound U g H (allowance-63*0.002676380920)) :
    RemainingEnergyBound U g H allowance := by
  obtain ⟨ε,hε,c,hc,paid⟩ := paid
  obtain ⟨d,hd,raw⟩ := uncreditedRawCost_priced U g H
  let k : ℝ := 63*0.002676380920
  have kpos : 0≤k := by norm_num [k]
  have small := (tendsto_scaleU_stage (M0:=M₀) (Qcl:=Qc) (by norm_num [blockScale] : 1≤blockScale)).mul_const k
  refine ⟨fun L => ε L+scaleU blockScale M₀ Qc stageTau L*k,?_,c+k*d,add_nonneg hc (mul_nonneg kpos hd),?_⟩
  · simpa only [zero_mul,add_zero] using hε.add small
  filter_upwards [paid,raw,eventually_ge_atTop 1] with L hP hR hL
  intro C hC hi B hB hY
  have hp := hP C hC hi B hB hY
  let Z := (1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B+
    d*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  have zpos : 0≤Z := add_nonneg (mul_nonneg (add_nonneg zero_le_one (scaleU_nonneg _ _ _ _ _))
    (Param.counterexample_pos params hC hY).le)
    (mul_nonneg (mul_nonneg hd (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ B))
  have h (left) := (hR C hC hi B hB hY left).trans
    (mul_le_mul_of_nonneg_right (higherRawPrice_le U g H bmor anchor L) zpos)
  have pow_le : (L:ℝ)^(-(1/250:ℝ)) ≤ (L:ℝ)^(-cancellationDecay) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hL) (by norm_num [cancellationDecay])
  have err := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pow_le (mul_nonneg kpos hd))
    (density_nonneg (blockScale*L) B)
  have hl := h true
  have hr := h false
  unfold remainingEnergy
  unfold energyAfterRaw at hp
  rw [JointClosing.remainder_add]
  change _ ≤ _+(_+((k*d*(L:ℝ)^(-cancellationDecay))*density (blockScale*L) B))
  dsimp only [k] at err ⊢
  linarith only [hp,hl,hr,err]

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
