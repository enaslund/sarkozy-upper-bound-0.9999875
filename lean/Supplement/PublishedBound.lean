module

public import Supplement.ClosingPaper
public import Supplement.PhysicalBlocks
public import Supplement.LedgerInputs
public import Supplement.FourCycleModes
public import Supplement.UpperScaleNormalizer

/-!
# The published saving from the selected physical records

Use the same middle and upper specification in the reference law, tagged first
stage, Gram brackets, envelope estimates and joint allocation. All scalar
allowances come from the closing-input channel values. The elementary modes
of the four-cycle matrix are discharged in the reduction to its residual bound.
-/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected

open Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.BlockAnchor Sarkozy.MainTarget
open Sarkozy.MainAnchor Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper
open Sarkozy.RecordInduction.BlockClosing

/-- On an actual upper site, the selected law has the same full mass used by
the normalized comparison prices. -/
theorem selected_upper_normalizer (A : LocalInputs) (hW : Target.Weil) (b : Blk) (i : Fin 310)
    (hs : blockSite b = .inr i) (r : ℝ) :
    (upperWeights (spec A hW b)).map (fun W => PartV.upPoly W r) =
      some (1 + (UpperScale.factor i : ℝ) * (PartV.upPoly (UpperRecords.bandWeights i) r - 1)) := by
  rw [spec_upper_weights A hW b i hs]
  exact congrArg some (UpperScale.band_normalizer i r)

/-- The paper's saving under its remaining finite-field, physical-record and
pricing estimates. Each robust estimate refers to the same comparison built
from the selected block laws and the physical tail. -/
theorem publishedBound
    (hW : Target.Weil) (hMR : Target.MovingRoot) (hr : DLK.FourCycleResidual)
    (A : LocalInputs)
    (F : PhysicalRecords hW hMR (DLK.fourCycle_iff_residual.mpr hr)
      (spec A hW) (paperIn PaperNumbers.paperCell) (gramInputs A hW))
    {d : LedgerInputs.Channel → ℝ} (hd : LedgerInputs.Enclosed d)
    (hL : F.toData.L₀ ≤ d .firstStage) (hB : F.toData.B ≤ d .bracket)
    (hT : F.ME.T ≤ (LedgerInputs.ledger d).T) (hR : paperRIAt decay ≤ d .moment)
    (hSA : F.CL.S + F.CL.A ≤ (LedgerInputs.ledger d).S + (LedgerInputs.ledger d).A)
    (JA : JointAllocation F.toData (LedgerInputs.ledger d).jointConstant)
    (hSF : SharpFirstTerms F.toData)
    (hfix : FixedIntervalEnvelopeEnergies F.toData (index_coprime_block F.toData))
    (henv : EnvelopeEnergies F.toData (index_coprime_block F.toData)) :
    Target.SarkozyBound Target.epsPaper :=
  F.powerSavingBound (LedgerInputs.ledger_bounds hd) hL hB hT hR hSA JA hSF hfix henv

end Sarkozy.RecordInduction.Selected
