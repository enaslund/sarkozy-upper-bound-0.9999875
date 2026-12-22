module

public import Supplement.PublishedReducedInputs
public import Supplement.BandPrimeCounts
public import Supplement.SteinbergTable
public import Supplement.MovingRootResidual
public import Supplement.UpperBandPrimeInputs

/-! The published saving using the odd-degree and twisted analytic inputs,
the cuspidal part of the projective table, and the selected prime-level cuts. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.Selected

open Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.BlockAnchor Sarkozy.MainTarget
open Sarkozy.MainAnchor Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.EnvelopesPaper
open Sarkozy.RecordInduction.BlockClosing

/-- The remaining physical inputs all use the same reference and comparison laws.
Odd-degree root sums, genuinely twisted moments, the cuspidal data and the prime
cuts suffice for the analytic and band inputs used by the earlier endpoint. -/
theorem publishedBound_of_analytic_inputs
    (w : Target.OddDegreeWeil) (m : Target.MovingTrace.TwistedMoments)
    (tables : DLK.CuspidalProjectiveTables) (A : PrimeLocalInputs)
    (I : Repair.PrefixFamily w.toWeil (m.toMovingRoot w.toWeil) (DLK.fourCycle_of_constituents
      (DLK.constituents_of_projectiveTables tables.toResidual.toTables)) A.toReducedLocalInputs.toLocalInputs)
    (G : Repair.Refinement I.toFamily) {d : LedgerInputs.Channel → ℝ} (hd : LedgerInputs.Enclosed d)
    (P : Repair.MiddleComplementBounds G d) (hθ : UpperPrice.BandPrimeCounts)
    (hUnits : ∑ p ∈ indexPrimes PartV.Q3 \ indexPrimes 128, IndexMoment.priceUnits p ≤ 224597044484255648) :
    let H := P.toPrefixBounds.toComplementBounds
    let SI := Repair.summability H
    let F := withAtomPrices (Repair.physical H SI) (Repair.atomPrices H SI)
    F.toData.L₀ ≤ d .firstStage → F.toData.B ≤ d .bracket →
    JointAllocation F.toData (LedgerInputs.ledger d).jointConstant →
    SharpFirstTerms F.toData → F.FixedTerms → F.UniformTerms → Target.SarkozyBound Target.epsPaper := by
  intro H SI F hL hB JA hSF hfix henv
  have hFour := DLK.fourCycle_of_constituents
    (DLK.constituents_of_projectiveTables tables.toResidual.toTables)
  apply publishedBound_of_band_charges w.toWeil (m.toMovingRoot w.toWeil)
    (DLK.fourCycle_iff_residual.mp hFour) A.toReducedLocalInputs.toLocalInputs F hd hL hB
    (IndexMoment.moment_of_tail_units hd hUnits) hθ.charges I.toFamily.localPrices _ _ JA hSF hfix henv
  · exact le_rfl
  · change (d .sym + UpperPrice.upperSum I.toFamily.symPrice) +
      (d .skew + UpperPrice.upperSum I.toFamily.skewPrice) ≤ _
    linarith only

end Sarkozy.RecordInduction.Selected
