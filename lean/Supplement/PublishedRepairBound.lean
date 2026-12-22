module

public import Supplement.FourCycleProjectionMultiplicity
public import Supplement.PhysicalUpperRecordsMatching
public import Supplement.PhysicalUpperRecordsMixture
public import Supplement.LowBandCharges

/-! The published saving from the projective character table, the two-layer
physical reference laws and the nine remaining far-band charge enclosures. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.Selected

open Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.BlockAnchor Sarkozy.MainTarget
open Sarkozy.MainAnchor Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.EnvelopesPaper
open Sarkozy.RecordInduction.BlockClosing

/-- The reference, comparison, matching measures, summability and energy
estimates all refer to the same construction. On the low bands the real cell
enclosures are obtained from the kernel-checked arithmetic. -/
theorem publishedBound_of_repair_laws (hW : Target.Weil) (hMR : Target.MovingRoot)
    (tables : DLK.ProjectiveCharacterTables) (A : LocalInputs)
    (I : Repair.Family hW hMR (DLK.fourCycle_of_constituents
      (DLK.constituents_of_projectiveTables tables)) A)
    (G : Repair.Refinement I) {d : LedgerInputs.Channel → ℝ} (hd : LedgerInputs.Enclosed d)
    (H : Repair.ComplementBounds G d)
    (SI : SummabilityInputs paperPP paperEP (Repair.onOthers G))
    (hBMOR : Target.BMOR) (far : ChargeIntervals.FarEnclosures)
    (hR : paperRIAt decay ≤ d .moment) :
    let F := withAtomPrices (Repair.physical H SI) (Repair.atomPrices H SI)
    F.toData.L₀ ≤ d .firstStage → F.toData.B ≤ d .bracket →
    JointAllocation F.toData (LedgerInputs.ledger d).jointConstant →
    SharpFirstTerms F.toData → F.FixedTerms → F.UniformTerms → Target.SarkozyBound Target.epsPaper := by
  intro F hL hB JA hSF hfix henv
  exact publishedBound_of_atom_prices hW hMR (DLK.constituents_of_projectiveTables tables) A
    (Repair.physical H SI) hd hBMOR (ChargeIntervals.all_enclosures far)
    I.localPrices (Repair.atomPrices H SI) hL hB hR JA hSF hfix henv

end Sarkozy.RecordInduction.Selected
