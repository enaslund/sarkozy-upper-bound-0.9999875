module

public import Supplement.ClosingRoutes
public import Supplement.PhysicalTail
public import Sarkozy.TheoremCBlock.DensityTransfer
public import Sarkozy.JointClosing.Main
public import Sarkozy.GramBracketPaper.Paper

/-!
# The record-exponent block comparison with the chosen physical prefix

The reference law comes from the same block specification as the first stage
and its Gram bracket. The index uses the paper's certified depth envelope at
the published price exponent. The remaining block records and all robust
bounds refer to this single comparison.
-/

@[expose] public section

namespace Sarkozy.RecordInduction.BlockClosing

open Sarkozy.PartVLaws Sarkozy.CancellationSteps Sarkozy.FirstStagePaper Sarkozy.GramBracketPaper
open Sarkozy.MainTarget Sarkozy.MainAnchor Sarkozy.BlockAnchor
open Sarkozy.Comparison (PrimitiveLedger)

variable {B : Type} [Fintype B] [DecidableEq B] {blockOf : PaperJ0 → B}
  (hW : Target.Weil) (hMR : Target.MovingRoot) (hFour : Target.FourCycle)
  (spec : ∀ b, PaperBlockSpec blockOf b) (In : FirstStageInputs blockOf)
  (Gi : GramInputs blockOf spec)

/-- The certified coupled index on the six chambers with the price exponent of the paper. -/
noncomputable def recordIndex : TheoremC.IndexLaw paperPr paperH Chamber :=
  Sarkozy.PaperData.paperIndexLaw
    (paperIndexEnvelopeAt decay (by norm_num [decay]) IndexCert.paperIndexBound)

/-- The remaining comparison-law, matching-envelope and summability data over
the specified first stage and Gram bracket. -/
structure PhysicalRecords where
  CL : TheoremCBlock.ComparisonLaw decay paperM0 (paperAtomMap blockOf) paperTail
    (paperSelAt (paperAtomMap blockOf) decay) paperPP paperEP paperQueries
    (firstStagePaper blockOf decay (paperSelAt (paperAtomMap blockOf) decay) hW spec
      (TailCorrCore.tailInputsCorr hW hMR hFour) In)
  ME : TheoremCBlock.MatchingEnvelopes decay paperM0 (paperAtomMap blockOf) paperTail
    (gramBracketPaper blockOf decay (paperSelAt (paperAtomMap blockOf) decay) hW spec
      (TailCorrCore.tailInputsCorr hW hMR hFour) In Gi) CL
  SM : TheoremCBlock.Summability decay paperM0 (paperAtomMap blockOf) paperTail ME

variable {hW hMR hFour spec In Gi}

/-- The common data for the robust estimates. The joint argument supplies its
own mean credit through the common diagonal allocation. -/
noncomputable def PhysicalRecords.toData (F : PhysicalRecords hW hMR hFour spec In Gi) :
    TheoremCBlock.ComparisonData decay paperM0 (paperAtomMap blockOf) paperTail
      paperPr paperH Chamber where
  S := blockPaperStandingAt (paperAtomMap blockOf) decay (by norm_num [decay]) recordIndex
  R := v2Reference blockOf hW spec (TailCorrCore.tailInputsCorr hW hMR hFour)
  FS := firstStagePaper blockOf decay _ hW spec _ In
  GB := gramBracketPaper blockOf decay _ hW spec _ In Gi
  CL := F.CL
  ME := F.ME
  MC := JointClosing.zeroMeanCredit decay F.ME
  SM := F.SM

/-- The energy in the local block estimates is exactly the prefixed functional
of the specified physical law, at every scale and on every finite set. -/
theorem PhysicalRecords.energy_eq (F : PhysicalRecords hW hMR hFour spec In Gi)
    (L : ℕ) (A : Finset ℤ) :
    F.toData.Y L A = Functional.prefixedFunctional paperM0 paperTail
      (Comparison.paperLaw paperM0 paperTail (paperPrefixLaw (paperBlockAtomsOf hW spec))
        (tailFamilyFrom PartV.P4)) L A :=
  BlockFrame.energyFirst_blockRefLaws paperM0 (paperAtomMap blockOf) paperTail
    F.toData.R.μ₀ F.toData.R.μp L A

/-- The local estimates give the precise closing input used by
`RecordInduction.physicalTail_powerSavingBound` for the specified prefix. -/
theorem PhysicalRecords.closingEstimates (F : PhysicalRecords hW hMR hFour spec In Gi)
    {l : PrimitiveLedger} (hL : F.toData.L₀ ≤ l.L₀) (hB : F.toData.B ≤ l.B)
    (hT : F.ME.T ≤ l.T) (hR : paperRIAt decay ≤ l.R_I)
    (hSA : F.CL.S + F.CL.A ≤ l.S + l.A)
    (JA : JointAllocation F.toData l.jointConstant) (hSF : SharpFirstTerms F.toData)
    (hfix : FixedIntervalEnvelopeEnergies F.toData (index_coprime_block F.toData))
    (henv : EnvelopeEnergies F.toData (index_coprime_block F.toData)) :
    Nonempty (Param.ClosingEstimates params (Functional.prefixedFunctional paperM0 paperTail
      (Comparison.paperLaw paperM0 paperTail (paperPrefixLaw (paperBlockAtomsOf hW spec))
        (tailFamilyFrom PartV.P4))) 6 l.L₀ l.J (wrapCost l) l.jointConstant) := by
  obtain ⟨e⟩ := ledgerClosingEstimates F.toData (index_coprime_block F.toData)
    card_chamber hL hB hT hR hSA JA hSF (TheoremCBlock.densityCancellation_paper_block _)
    hfix henv
  exact ⟨e.transfer fun L A _ => F.energy_eq L A⟩

/-- At the chosen physical prefix and tail, the remaining primitive comparisons
and the four local analytic estimates imply the published bound. -/
theorem PhysicalRecords.powerSavingBound (F : PhysicalRecords hW hMR hFour spec In Gi)
    {l : PrimitiveLedger} (hl : l.Bounds) (hL : F.toData.L₀ ≤ l.L₀) (hB : F.toData.B ≤ l.B)
    (hT : F.ME.T ≤ l.T) (hR : paperRIAt decay ≤ l.R_I)
    (hSA : F.CL.S + F.CL.A ≤ l.S + l.A)
    (JA : JointAllocation F.toData l.jointConstant) (hSF : SharpFirstTerms F.toData)
    (hfix : FixedIntervalEnvelopeEnergies F.toData (index_coprime_block F.toData))
    (henv : EnvelopeEnergies F.toData (index_coprime_block F.toData)) :
    Target.SarkozyBound Target.epsPaper := by
  obtain ⟨e⟩ := F.closingEstimates hL hB hT hR hSA JA hSF hfix henv
  exact physicalTail_powerSavingBound (paperBlockAtomsOf hW spec) hW hMR hFour hl e

end Sarkozy.RecordInduction.BlockClosing
