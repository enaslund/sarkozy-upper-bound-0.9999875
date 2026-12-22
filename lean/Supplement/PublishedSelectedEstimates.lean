module

public import Supplement.PublishedAnalyticInputs
public import Supplement.PairTableSpanning
public import Supplement.NormalizedMovingRoot
public import Supplement.MiddleRootPrimeInputs
public import Supplement.BandPrimeJumps
public import Supplement.IndexMomentCertified
public import Supplement.SharpFirstModels

/-! The published exponent with the physical inputs specialized to the recorded
scalar allowances. The class counts and the finite index-price bound are theorems. -/

@[expose] public section

namespace Sarkozy.RecordInduction

/-- A concrete setting of the closing ledger inside the source intervals.
The middle and first-stage cost bounds can use the upper endpoints. The
joint allocation must satisfy the joint constant for this same choice. -/
noncomputable def LedgerInputs.publishedChannels (k : LedgerInputs.Channel) : ℝ :=
  (LedgerInputs.limits k).hi

theorem LedgerInputs.publishedChannels_enclosed : LedgerInputs.Enclosed LedgerInputs.publishedChannels :=
  fun k => ⟨(LedgerInputs.lower_endpoints_enclosed k).2, le_rfl⟩

namespace Selected
open Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.BlockAnchor Sarkozy.MainTarget
open Sarkozy.MainAnchor Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.EnvelopesPaper
open Sarkozy.RecordInduction.BlockClosing

/-- The physical cardinality theorem with the verified projective class counts and ordered-pair decomposition,
selected middle and upper block arithmetic, and the full finite index moment. -/
theorem publishedBound_of_selected_estimates
    (w : Target.NormalizedOddDegreeWeil) (m : Target.MovingTrace.NormalizedTwistedMoments)
    (cuspidal : DLK.CuspidalRealizations) (A : SelectedPrimeInputs)
    (I : Repair.PrefixFamily w.toOddDegreeWeil.toWeil (m.toTwistedMoments.toMovingRoot w.toOddDegreeWeil.toWeil)
      (DLK.fourCycle_of_constituents (DLK.constituents_of_projectiveTables cuspidal.toSpanning.toTables.toResidual.toTables))
      A.toPrimeLocalInputs.toReducedLocalInputs.toLocalInputs)
    (G : Repair.Refinement I.toFamily) (P : Repair.MiddleComplementBounds G LedgerInputs.publishedChannels)
    (hθ : UpperPrice.BandJumpBounds) :
    let H := P.toPrefixBounds.toComplementBounds
    let SI := Repair.summability H
    let F := withAtomPrices (Repair.physical H SI) (Repair.atomPrices H SI)
    F.toData.L₀ ≤ LedgerInputs.publishedChannels .firstStage →
    F.toData.B ≤ LedgerInputs.publishedChannels .bracket →
    JointAllocation F.toData (LedgerInputs.ledger LedgerInputs.publishedChannels).jointConstant →
    F.SharpFibreModels → F.FixedTerms → F.UniformTerms → Target.SarkozyBound Target.epsPaper := by
  intro H SI F hL hB JA hm hfix hu
  apply publishedBound_of_analytic_inputs w.toOddDegreeWeil m.toTwistedMoments cuspidal.toSpanning.toTables A.toPrimeLocalInputs
    I G LedgerInputs.publishedChannels_enclosed P hθ.toBandPrimeCounts IndexMoment.certified_tail_units hL hB JA
    (F.sharpFirstTerms (F.sharpFibreMoments_of_models hm)) hfix hu

end Selected
end Sarkozy.RecordInduction
