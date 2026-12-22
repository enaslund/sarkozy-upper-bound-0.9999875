module

public import Supplement.PublishedRepairBound
public import Supplement.FarBandCharges

/-! The published saving with all upper-band charge inequalities discharged. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.Selected

open Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.BlockAnchor Sarkozy.MainTarget
open Sarkozy.MainAnchor Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.EnvelopesPaper
open Sarkozy.RecordInduction.BlockClosing

/-- The reference, comparison, matching measures, summability and energy
estimates all refer to the same construction. All upper-band charge enclosures use the kernel-checked arithmetic. -/
theorem publishedBound_of_verified_prices (hW : Target.Weil) (hMR : Target.MovingRoot)
    (tables : DLK.ProjectiveCharacterTables) (A : LocalInputs)
    (I : Repair.Family hW hMR (DLK.fourCycle_of_constituents
      (DLK.constituents_of_projectiveTables tables)) A)
    (G : Repair.Refinement I) {d : LedgerInputs.Channel → ℝ} (hd : LedgerInputs.Enclosed d)
    (H : Repair.ComplementBounds G d)
    (SI : SummabilityInputs paperPP paperEP (Repair.onOthers G))
    (hBMOR : Target.BMOR)
    (hR : paperRIAt decay ≤ d .moment) :
    let F := withAtomPrices (Repair.physical H SI) (Repair.atomPrices H SI)
    F.toData.L₀ ≤ d .firstStage → F.toData.B ≤ d .bracket →
    JointAllocation F.toData (LedgerInputs.ledger d).jointConstant →
    SharpFirstTerms F.toData → F.FixedTerms → F.UniformTerms → Target.SarkozyBound Target.epsPaper := by
  exact publishedBound_of_repair_laws hW hMR tables A I G hd H SI hBMOR
    ChargeIntervals.far_enclosures hR

end Sarkozy.RecordInduction.Selected
