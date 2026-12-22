module

public import Supplement.PublishedBound
public import Supplement.PhysicalEnergies
public import Supplement.UpperPricePhysical
public import Supplement.UpperChargeCells

/-! Assembly at the published exponent from the local record prices,
the real log-cell enclosures, and termwise physical energy estimates. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.Selected

open Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.BlockAnchor Sarkozy.MainTarget
open Sarkozy.MainAnchor Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper
open Sarkozy.RecordInduction.BlockClosing

/-- The outward interval enclosures to be replayed for the actual log cells.
All algebra between these 1,550 inequalities and the final two upper prices
is verified in Lean. -/
def CellEnclosures : Prop :=
  ∀ i d, d ∈ UpperComparison.upperDegrees →
    ∑ j ∈ range (NumericalFields.bandN i), UpperPrice.chordCell decay d i j ≤ (UpperPrice.chargeQ i d : ℝ)

theorem publishedBound_of_band_charges
    (hW : Target.Weil) (hMR : Target.MovingRoot) (hr : DLK.FourCycleResidual)
    (A : LocalInputs)
    (F : PhysicalRecords hW hMR (DLK.fourCycle_iff_residual.mpr hr)
      (spec A hW) (paperIn PaperNumbers.paperCell) (gramInputs A hW))
    {d : LedgerInputs.Channel → ℝ} (hd : LedgerInputs.Enclosed d)
    (hL : F.toData.L₀ ≤ d .firstStage) (hB : F.toData.B ≤ d .bracket)
    (hR : paperRIAt decay ≤ d .moment)
    (hC : UpperPrice.ChargeBounds)
    {s a : Blk → ℝ} (hP : UpperPrice.LocalPrices s a)
    (hMatch : F.ME.T ≤ d .matching + UpperPrice.upperSum s + UpperPrice.upperSum a)
    (hComp : F.CL.S + F.CL.A ≤ d .sym + d .skew + UpperPrice.upperSum s + UpperPrice.upperSum a)
    (JA : JointAllocation F.toData (LedgerInputs.ledger d).jointConstant)
    (hSF : SharpFirstTerms F.toData) (hfix : F.FixedTerms) (henv : F.UniformTerms) :
    Target.SarkozyBound Target.epsPaper := by
  obtain ⟨hS, hA⟩ := UpperPrice.direct_prices hC hP
  have hs : UpperPrice.upperSum s ≤ (LedgerInputs.symUpper : ℝ) := hS.le.trans (by norm_num [LedgerInputs.symUpper])
  have ha : UpperPrice.upperSum a ≤ (LedgerInputs.skewUpper : ℝ) := hA.le.trans (by norm_num [LedgerInputs.skewUpper])
  apply publishedBound hW hMR hr A F hd hL hB _ hR _ JA hSF (F.fixedEnvelopeEnergies hfix) (F.envelopeEnergies henv)
  · exact hMatch.trans (add_le_add (add_le_add le_rfl hs) ha)
  · change F.CL.S + F.CL.A ≤ (d .sym + (LedgerInputs.symUpper : ℝ)) + (d .skew + (LedgerInputs.skewUpper : ℝ))
    linarith only [hComp, hs, ha]

theorem publishedBound_of_local_prices
    (hW : Target.Weil) (hMR : Target.MovingRoot) (hr : DLK.FourCycleResidual)
    (A : LocalInputs)
    (F : PhysicalRecords hW hMR (DLK.fourCycle_iff_residual.mpr hr)
      (spec A hW) (paperIn PaperNumbers.paperCell) (gramInputs A hW))
    {d : LedgerInputs.Channel → ℝ} (hd : LedgerInputs.Enclosed d)
    (hL : F.toData.L₀ ≤ d .firstStage) (hB : F.toData.B ≤ d .bracket)
    (hR : paperRIAt decay ≤ d .moment)
    (hBMOR : Target.BMOR) (hCells : CellEnclosures)
    {s a : Blk → ℝ} (hP : UpperPrice.LocalPrices s a)
    (hMatch : F.ME.T ≤ d .matching + UpperPrice.upperSum s + UpperPrice.upperSum a)
    (hComp : F.CL.S + F.CL.A ≤ d .sym + d .skew + UpperPrice.upperSum s + UpperPrice.upperSum a)
    (JA : JointAllocation F.toData (LedgerInputs.ledger d).jointConstant)
    (hSF : SharpFirstTerms F.toData) (hfix : F.FixedTerms) (henv : F.UniformTerms) :
    Target.SarkozyBound Target.epsPaper := by
  exact publishedBound_of_band_charges hW hMR hr A F hd hL hB hR
    (UpperPrice.chargeBounds_of_chordCells hBMOR hCells) hP hMatch hComp JA hSF hfix henv

end Sarkozy.RecordInduction.Selected
