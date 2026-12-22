module

public import Supplement.PhysicalSelectedFiniteUpperPhysicalGross
public import Supplement.PhysicalSelectedFiniteUpperGrossRemainder
public import Supplement.PhysicalSelectedFiniteUpperRawGram
public import Supplement.PhysicalSelectedFiniteUpperMeanCompletion

/-! Charge the actual comparison on nonempty finite upper support against
the mean on its own physical words, retaining the explicit complementary
energies and the first-stage background replacement. -/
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

local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "Fₗ" => blockLift paperM0 blocks paperTail

attribute [local irreducible] sites blockSites middleSites allowedRaw touchingEven rawCost rawPackedEnergy rawChange
set_option linter.constructorNameAsVariable false

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

local notation "D" => productionData H
local notation "AtomLaw" => TheoremCBlock.AtomMeasure paperM0 blocks paperTail


private theorem combine_actual {x raw base gross rest excess credit error : ℝ}
    (hx : x ≤ 63*(raw+excess)) (hr : |raw-base| ≤ error) (hb : base=gross+rest) :
    x-credit ≤ (63*gross-credit)+63*(rest+excess+error) := by
  linarith only [hx,(le_abs_self (raw-base)).trans hr,hb]

/-- The selected gross is the same family in the comparison and the mean.
All other CP4 records, all higher matching markings, and the Gram error
appear explicitly. -/
theorem signed_after_physical_credit :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (D).Y (fun L B => ∀left : Bool,
      -63*changedEnergy H .comparison L B-parityCredit U g H left L B ≤
        (63*grossDiagonal U g H left L B-parityCredit U g H left L B)+
        63*(uncreditedRawCost U g H left L B+excessCost U g H L B ((D).GB.N L)+
          ((1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B)*rawGramPrice U g H L+remainder c L B)) := by
  obtain ⟨c,hc,ht⟩ := rawCost_gram_transfer U g H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY left
  have partition := rawCost_partition U g H left L B
  rw [←grossDiagonal_eq_unframed U g H] at partition
  have h := combine_actual (credit:=parityCredit U g H left L B) (signed_raw_and_excess U g H L B)
    (hL C hC hi B hB hY) partition
  simpa only [add_assoc] using h

/-- Price the credited subseries at the published constants, after summing
styles and upper orientations. The two explicit residual families retain
their original physical energies. -/
theorem signed_after_published_credit (bmor : Target.BMOR) (anchor : StagePrice.AnchorCharges) :
    ∃ c₀ c₁ : ℝ,0 ≤ c₀ ∧ 0 ≤ c₁ ∧ Param.AtCounterexamples params (D).Y (fun L B => ∀left : Bool,
      -63*changedEnergy H .comparison L B-parityCredit U g H left L B ≤
        (upperGrossValue PublishedMiddlePrice.x PublishedMiddlePrice.v PublishedMiddlePrice.g-
          64*finiteUpperMeanValue PublishedMiddlePrice.x PublishedMiddlePrice.v PublishedMiddlePrice.g)*
          ((1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B+c₀*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)+
        63*(uncreditedRawCost U g H left L B+excessCost U g H L B ((D).GB.N L)+
          ((1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B)*rawGramPrice U g H L+remainder c₁ L B)) := by
  obtain ⟨c₀,h₀,price⟩ := gross_minus_credit_le_exponential U g H bmor anchor
  obtain ⟨c₁,h₁,actual⟩ := signed_after_physical_credit U g H
  refine ⟨c₀,c₁,h₀,h₁,?_⟩
  filter_upwards [price,actual] with L hp ha
  intro C hC hi B hB hY left
  exact (ha C hC hi B hB hY left).trans (add_le_add (hp C hC hi B hB hY left) le_rfl)

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
