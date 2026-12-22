module

public import Supplement.PhysicalSelectedFiniteUpperEmptyBackground
public import Supplement.PhysicalSelectedFiniteUpperEmptyMean
import all Supplement.PhysicalSelectedFiniteUpperEmptyMean
import all Supplement.PhysicalSelectedFiniteUpperGramPrice

/-! Lower bound at the published first-stage Gram price for the empty upper mean. -/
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
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail

local notation "Fₗ" => blockLift paperM0 blocks paperTail
local notation "AtomLaw" => TheoremCBlock.AtomMeasure paperM0 blocks paperTail
open Sarkozy.DensityChain

private theorem combine_base_mean {x y b s r p k e : ℝ} (h : -(s*r*p+e) ≤ x-y)
    (hb : x ≤ b) (hs : 0 ≤ s) (hk : r*p ≤ k) : y-(s*k+e) ≤ b := by
  have z := mul_le_mul_of_nonneg_left hk hs
  linarith only [h,hb,z]

private theorem physical_middle_gram :
    ∃ c : ℝ,0≤c ∧ Param.AtCounterexamples params (D).Y (fun L B => ∀ left : Bool,
      -( (1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B*(D).GB.Rerr*
          (∏a,(1+middleSiteCost U g H left L a))+remainder c L B) ≤
      diagonalIntegral (tensorLaw fun a => (D).GB.N L a+middleIncrement U g H left L a) (Fₗ L B) -
        diagonalIntegral (tensorLaw fun a => (D).GB.N₀ L a+middleIncrement U g H left L a) (Fₗ L B)) := by
  obtain ⟨c,hc,hh⟩ := physical_diagonal_background H
  refine ⟨c,hc,?_⟩
  filter_upwards [hh] with L hL
  intro C hC hi B hB hY left
  let Q := middleIncrement U g H left L
  let p := middleSiteCost U g H left L
  have f := middle_site_facts U g H left L
  have actual := hL C hC hi B hB hY Q p (fun a => (f a).1) (fun a => (f a).2.1)
    (fun a => (f a).2.2.1) (fun a => (f a).2.2.2.1) (fun a => (f a).2.2.2.2)
  dsimp only [Q,p] at actual
  exact actual


private theorem middle_gram_price (anchor : StagePrice.AnchorCharges) (left : Bool) (L : ℕ) :
    (D).GB.Rerr*(∏a,(1+middleSiteCost U g H left L a))≤0.000388904 := by
  have f := middle_site_facts U g H left L
  let p := middleSiteCost U g H left L
  have P := middle_product_price U g H left L
  have nn : 0≤∏a,(1+p a) := prod_nonneg fun a _ => add_nonneg zero_le_one (f a).2.2.2.1
  have gprice := mul_le_mul (fixed_gram_factor H anchor) P nn (by norm_num)
  exact gprice.trans (by norm_num)

/-- Uniform lower bound from the actual empty-upper mean on either side,
with the first-stage error paid a single time on all middle supports. -/
theorem basePositiveMean_le (anchor : StagePrice.AnchorCharges) :
    ∃ c : ℝ,0≤c ∧ Param.AtCounterexamples params (D).Y (fun L B => ∀ left : Bool,
      basePositiveMean U g H left L B-(((1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B)*0.000388904+
        remainder c L B) ≤ baseEnergy H (side left) L B) := by
  obtain ⟨c,hc,hh⟩ := physical_middle_gram U g H
  refine ⟨c,hc,?_⟩
  filter_upwards [hh] with L hL
  intro C hC hi B hB hY left
  have h := hL C hC hi B hB hY left
  have hy := mul_nonneg (add_nonneg zero_le_one (scaleU_nonneg blockScale M₀ Qc stageTau L))
    (Param.counterexample_pos params hC hY).le
  exact combine_base_mean h (base_form U g H left L B) hy (middle_gram_price U g H anchor left L)

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
