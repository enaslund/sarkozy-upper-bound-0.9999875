module

public import Supplement.PublishedBlockCharges
public import Supplement.SelectedCellVerified
public import Supplement.SelectedHistogramFirstTwoParts
public import Supplement.SelectedOperatorReduction
public import Supplement.SelectedMovingSymmetry

/-! The paper's saving from the actual prime histogram, the named analytic
inputs, and the remaining physical comparison and energy estimates. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected

open Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.BlockAnchor Sarkozy.MainTarget
open Sarkozy.MainAnchor Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.EnvelopesPaper
open Sarkozy.RecordInduction.BlockClosing

/-- The exact published saving and the round cardinality exponent 0.99999
from the same physical estimates. -/
theorem bounds_of_prime_histogram
    (w : Target.NormalizedOddDegreeWeil) (m : Target.MovingTrace.NormalizedTwistedMoments)
    (cuspidal : DLK.CuspidalRealizations) (A : SelectedOperatorInputs)
    (I : Repair.PrefixFamily w.toOddDegreeWeil.toWeil (m.toTwistedMoments.toMovingRoot w.toOddDegreeWeil.toWeil)
      (DLK.fourCycle_of_constituents (DLK.constituents_of_projectiveTables cuspidal.toSpanning.toTables.toResidual.toTables))
      (A.withRows w.toOddDegreeWeil.toWeil).toPrimeLocalInputs.toReducedLocalInputs.toLocalInputs)
    (G : Repair.Refinement I.toFamily) (P : Repair.MiddleComplementBounds G LedgerInputs.publishedChannels)
    (bmor : Target.BMOR) (hist : PaperNumbers.HistogramReplay.check StagePrice.HistLogs.binWeight = true) :
    let H := P.toPrefixBounds.toComplementBounds
    let SI := Repair.summability H
    let F := withAtomPrices (Repair.physical H SI) (Repair.atomPrices H SI)
    JointAllocation F.toData (LedgerInputs.ledger LedgerInputs.publishedChannels).jointConstant →
    F.SharpFibreModels → F.FixedTerms → F.UniformTerms →
      Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) := by
  intro H SI F JA hm hfix hu
  have h := publishedBound_of_block_charges w m cuspidal A I G P (UpperPrice.BandPrimeCounts.of_bmor bmor).jumpBounds
    (StagePrice.anchorCharges_of_partition bmor (StagePrice.HistLogs.histogram_iff.mpr hist) StagePrice.Cells.certified) JA hm hfix hu
  exact ⟨h,Target.sarkozyBound_mono (ε₁ := Target.epsPaper) (by norm_num [Target.epsPaper]) h⟩

/-- Both cardinality bounds with the first two physical prime parts proved and the two
observed upper quadratic forms supplied by the full EL22 bound. -/
theorem bounds_of_remaining_prime_histogram
    (w : Target.NormalizedOddDegreeWeil) (m : Target.MovingTrace.ResidualTwistedMoments)
    (cuspidal : DLK.CuspidalRealizations) (A : ReducedOperatorInputs)
    (I : Repair.PrefixFamily w.toOddDegreeWeil.toWeil (m.toNormalized.toTwistedMoments.toMovingRoot w.toOddDegreeWeil.toWeil)
      (DLK.fourCycle_of_constituents (DLK.constituents_of_projectiveTables cuspidal.toSpanning.toTables.toResidual.toTables))
      (A.toOperatorInputs.withRows w.toOddDegreeWeil.toWeil).toPrimeLocalInputs.toReducedLocalInputs.toLocalInputs)
    (G : Repair.Refinement I.toFamily) (P : Repair.MiddleComplementBounds G LedgerInputs.publishedChannels)
    (bmor : Target.BMOR) (hist : PaperNumbers.HistogramReplay.checkParts StagePrice.HistLogs.binWeight 2 33 = true) :
    let H := P.toPrefixBounds.toComplementBounds
    let SI := Repair.summability H
    let F := withAtomPrices (Repair.physical H SI) (Repair.atomPrices H SI)
    JointAllocation F.toData (LedgerInputs.ledger LedgerInputs.publishedChannels).jointConstant →
    F.SharpFibreModels → F.FixedTerms → F.UniformTerms →
      Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) := by
  exact bounds_of_prime_histogram w m.toNormalized cuspidal A.toOperatorInputs I G P bmor
    (PaperNumbers.HistogramReplay.check_after_two_parts.mp hist)

end Sarkozy.RecordInduction.Selected
