module

public import Supplement.PhysicalSelectedFiniteUpperPricedResidual
public import Supplement.PhysicalSelectedFiniteUpperRawGramParityPrice

/-! The finite upper energy bound after paying the Gram errors on both the
actual comparison and the actual mean. -/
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

/-- Only uncredited raw comparison words and the excess changes remain on
the physical energy side. Each occurs with its actual first-stage background. -/
theorem signed_after_gram (bmor : Target.BMOR) (anchor : StagePrice.AnchorCharges) :
    ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ Param.AtCounterexamples params (D).Y (fun L B => ∀ left : Bool,
      -63*changedEnergy H .comparison L B - changedEnergy H (side left) L B ≤
        2.038462213723*((1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B+
          c₀*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) +
        63*(uncreditedRawCost U g H left L B + excessCost U g H L B ((D).GB.N L)) + remainder c₁ L B) := by
  obtain ⟨c₀,c₁,h₀,h₁,price⟩ := signed_after_priced_mean U g H bmor anchor
  refine ⟨c₀,c₁,h₀,h₁,?_⟩
  filter_upwards [price] with L hp
  intro C hC hi B hB hY left
  have hy := mul_nonneg (add_nonneg zero_le_one (scaleU_nonneg blockScale M₀ Qc stageTau L))
    (Param.counterexample_pos params hC hY).le
  have he := mul_nonneg (mul_nonneg h₀ (Real.rpow_nonneg (Nat.cast_nonneg L) (-(1/250:ℝ)))) (density_nonneg (blockScale*L) B)
  linarith only [hp C hC hi B hB hY left, mul_le_mul_of_nonneg_left (rawGramPrice_le_parity U g H bmor anchor L) hy, he]

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
