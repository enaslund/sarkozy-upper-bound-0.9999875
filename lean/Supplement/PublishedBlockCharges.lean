module

public import Supplement.PublishedSelectedEstimates
public import Supplement.SelectedMiddleOperators
public import Supplement.SelectedStageRepricing
public import Supplement.SelectedStageScalar
public import Sarkozy.TargetConclusion

/-! The cardinality theorem at the published saving, with all six middle rows
proved and both scalar costs derived from the selected partition. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected

open Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.BlockAnchor Sarkozy.MainTarget
open Sarkozy.MainAnchor Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.EnvelopesPaper
open Sarkozy.RecordInduction.BlockClosing

theorem stage_and_bracket (h : StagePrice.AnchorCharges)
    (A : LocalInputs) (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle)
    (F : PhysicalRecords w m f (spec A w) (paperIn PaperNumbers.paperCell) (gramInputs A w)) :
    F.toData.L₀ ≤ LedgerInputs.publishedChannels .firstStage ∧
    F.toData.B ≤ LedgerInputs.publishedChannels .bracket := by
  obtain ⟨hP,hd,hv,hU⟩ := StageCharges.bounds A w m f F
  obtain ⟨hp',hd',hv',hu'⟩ := StagePrice.physicalTotals h StagePrice.reprice_le
  have H := StagePrice.scalar_bounds (hP.trans hp') (hU.trans hu') F.toData.dT_nonneg
    F.toData.vT_nonneg (fun j => (hd j).trans hd') (fun j => (hv j).trans hv')
  refine ⟨H.1, ?_⟩
  change Real.exp F.toData.GB.U₀ + Real.exp F.toData.GB.U₀ *
    RecordExpansion.tagSeries F.toData.FS.dT F.toData.FS.vT ≤ ((LedgerInputs.limits .bracket).hi:ℝ)
  have hb := H.2
  rw [mul_add,mul_one] at hb
  exact hb

/-- The original prime partition at the middle anchor controls both physical costs.
The remaining record, envelope and allocation inputs refer to one common law. -/
theorem publishedBound_of_block_charges
    (w : Target.NormalizedOddDegreeWeil) (m : Target.MovingTrace.NormalizedTwistedMoments)
    (cuspidal : DLK.CuspidalRealizations) (A : SelectedOperatorInputs)
    (I : Repair.PrefixFamily w.toOddDegreeWeil.toWeil (m.toTwistedMoments.toMovingRoot w.toOddDegreeWeil.toWeil)
      (DLK.fourCycle_of_constituents (DLK.constituents_of_projectiveTables cuspidal.toSpanning.toTables.toResidual.toTables))
      (A.withRows w.toOddDegreeWeil.toWeil).toPrimeLocalInputs.toReducedLocalInputs.toLocalInputs)
    (G : Repair.Refinement I.toFamily) (P : Repair.MiddleComplementBounds G LedgerInputs.publishedChannels)
    (hθ : UpperPrice.BandJumpBounds) (h : StagePrice.AnchorCharges) :
    let H := P.toPrefixBounds.toComplementBounds
    let SI := Repair.summability H
    let F := withAtomPrices (Repair.physical H SI) (Repair.atomPrices H SI)
    JointAllocation F.toData (LedgerInputs.ledger LedgerInputs.publishedChannels).jointConstant →
    F.SharpFibreModels → F.FixedTerms → F.UniformTerms → Target.SarkozyBound Target.epsPaper := by
  intro H SI F JA hm hfix hu
  obtain ⟨hL,hB⟩ := stage_and_bracket h _ _ _ _ F
  exact publishedBound_of_selected_estimates w m cuspidal (A.withRows w.toOddDegreeWeil.toWeil) I G P
    hθ hL hB JA hm hfix hu

end Sarkozy.RecordInduction.Selected
