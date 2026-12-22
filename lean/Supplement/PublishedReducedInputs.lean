module

public import Supplement.PublishedVerifiedPrices
public import Supplement.PrincipalSeriesTable
public import Supplement.VerifiedLocalInputs
public import Supplement.RepairSummabilityMiddle
public import Supplement.IndexMomentPrefix

/-! The published saving with the principal series, middle fold gates, duplicate
upper estimates and weighted summability supplied by the supplement. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.Selected

open Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.BlockAnchor Sarkozy.MainTarget
open Sarkozy.MainAnchor Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.EnvelopesPaper
open Sarkozy.RecordInduction.BlockClosing

/-- For the physical tail and matching refinements on blocks, all six prices
and energy hypotheses below refer to the same comparison and matching laws. -/
theorem publishedBound_of_prefix_estimates (hW : Target.Weil) (hMR : Target.MovingRoot)
    (tables : DLK.ResidualProjectiveTables) (A : ReducedLocalInputs)
    (I : Repair.PrefixFamily hW hMR (DLK.fourCycle_of_constituents
      (DLK.constituents_of_projectiveTables tables.toTables)) A.toLocalInputs)
    (G : Repair.Refinement I.toFamily) {d : LedgerInputs.Channel → ℝ} (hd : LedgerInputs.Enclosed d)
    (P : Repair.MiddleComplementBounds G d) (hBMOR : Target.BMOR)
    (hUnits : ∑ p ∈ indexPrimes PartV.Q3 \ indexPrimes 128, IndexMoment.priceUnits p ≤ 224597044484255648) :
    let H := P.toPrefixBounds.toComplementBounds
    let SI := Repair.summability H
    let F := withAtomPrices (Repair.physical H SI) (Repair.atomPrices H SI)
    F.toData.L₀ ≤ d .firstStage → F.toData.B ≤ d .bracket →
    JointAllocation F.toData (LedgerInputs.ledger d).jointConstant →
    SharpFirstTerms F.toData → F.FixedTerms → F.UniformTerms → Target.SarkozyBound Target.epsPaper := by
  exact publishedBound_of_verified_prices hW hMR tables.toTables A.toLocalInputs I.toFamily
    (Repair.prefixOnly (Repair.blockRefinement G)) hd P.toPrefixBounds.toComplementBounds
    (Repair.summability P.toPrefixBounds.toComplementBounds) hBMOR (IndexMoment.moment_of_tail_units hd hUnits)

end Sarkozy.RecordInduction.Selected
