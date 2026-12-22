module

public import Supplement.PhysicalSelectedJointHeadroom
public import Supplement.PublishedPartition

/-! The physical comparison can use any joint price whose complete,
six-query ledger closes. The existing partition, energy estimates, and
published exponent are the same throughout. -/
@[expose] public section
namespace Sarkozy.RecordInduction.BlockClosing

open Sarkozy.PartVLaws Sarkozy.CancellationSteps Sarkozy.FirstStagePaper Sarkozy.GramBracketPaper
  Sarkozy.MainTarget Sarkozy.MainAnchor Sarkozy.BlockAnchor
open Sarkozy.Comparison (PrimitiveLedger jointTheta)

private noncomputable def ledgerAt (l : PrimitiveLedger) (H : ℝ) : PrimitiveLedger :=
  {l with upperError := l.upperError + (H-l.jointConstant)}

private theorem ledgerAt_jointConstant (l : PrimitiveLedger) (H : ℝ) : (ledgerAt l H).jointConstant=H := by
  simp only [ledgerAt,PrimitiveLedger.jointConstant,PrimitiveLedger.E]
  ring

/-- The individual physical comparisons bound the first-stage, moment,
and wrapping costs and leave the joint price as its own parameter. -/
theorem PhysicalRecords.powerSavingBound_at_jointTheta {B : Type} [Fintype B] [DecidableEq B] {blockOf : PaperJ0 → B}
    {w : Target.Weil} {m : Target.MovingRoot} {f : Target.FourCycle} {sp : ∀ b,PaperBlockSpec blockOf b}
    {In : FirstStageInputs blockOf} {Gi : GramInputs blockOf sp} (F : PhysicalRecords w m f sp In Gi)
    {l : PrimitiveLedger} {H : ℝ} (hclose : jointTheta 6 l.L₀ l.J (wrapCost l) H<1)
    (hL : F.toData.L₀ ≤ l.L₀) (hB : F.toData.B ≤ l.B) (hT : F.ME.T ≤ l.T)
    (hR : paperRIAt decay ≤ l.R_I) (hSA : F.CL.S + F.CL.A ≤ l.S + l.A)
    (JA : JointAllocation F.toData H) (hSF : SharpFirstTerms F.toData)
    (hfix : FixedIntervalEnvelopeEnergies F.toData (index_coprime_block F.toData))
    (henv : EnvelopeEnergies F.toData (index_coprime_block F.toData)) : Target.SarkozyBound Target.epsPaper := by
  let led := ledgerAt l H
  have he : led.jointConstant=H := ledgerAt_jointConstant l H
  have ja : JointAllocation F.toData led.jointConstant := he.symm ▸ JA
  obtain ⟨e⟩ := F.closingEstimates (l:=led) hL hB hT hR hSA ja hSF hfix henv
  rw [he] at e
  let bk := paperBlockAtomsOf w sp
  exact paper_powerSavingBound_at_jointTheta paperM0 paperTail (fun _ j => paperTail_prime j)
    (fun _ _ _ h => Subtype.ext h) (paperPrefixLaw bk) (tailFamilyFrom PartV.P4)
    (paperPrefix_unif bk) (paperPrefix_rp bk).slot (fun q _ hq => tailFamilyFrom_unifp PartV.P4 q hq)
    (fun q _ hq => (tailFamilyFrom_rpp w le_rfl (TailCorrCore.tailInputsValid w m f) q hq).slot)
    (physicalTail_unit w) hclose e

end Sarkozy.RecordInduction.BlockClosing

namespace Sarkozy.RecordInduction.Selected

open Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.BlockAnchor Sarkozy.MainTarget
  Sarkozy.MainAnchor Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.EnvelopesPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.Comparison

/-- Any specified joint price that closes the six-query recurrence suffices. -/
theorem bounds_of_selected_joint_price (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle)
    (A : LocalInputs) (I : Repair.PrefixFamily w m f A) (G : Repair.Refinement I.toFamily)
    (P : Repair.MiddleComplementBounds G LedgerInputs.publishedChannels)
    (bmor : Target.BMOR) (anchor : StagePrice.AnchorCharges) (price : ℝ)
    (close : let l := LedgerInputs.ledger LedgerInputs.publishedChannels
      jointTheta 6 l.L₀ l.J (wrapCost l) price < 1) :
    let H := P.toPrefixBounds.toComplementBounds
    let SI := Repair.summability H
    let F := withAtomPrices (Repair.physical H SI) (Repair.atomPrices H SI)
    JointAllocation F.toData price →
    F.SharpFibreModels → F.FixedTerms → F.UniformTerms →
      Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) := by
  intro H SI F JA hm hfix hu
  let d := LedgerInputs.publishedChannels
  let l := LedgerInputs.ledger d
  obtain ⟨st,br⟩ := stage_and_bracket anchor A w m f F
  obtain ⟨hs,ha⟩ := UpperPrice.direct_prices (UpperPrice.BandPrimeCounts.of_bmor bmor).charges I.toFamily.localPrices
  have s : UpperPrice.upperSum I.toFamily.symPrice ≤ (LedgerInputs.symUpper:ℝ) := hs.le.trans (by norm_num [LedgerInputs.symUpper])
  have a : UpperPrice.upperSum I.toFamily.skewPrice ≤ (LedgerInputs.skewUpper:ℝ) := ha.le.trans (by norm_num [LedgerInputs.skewUpper])
  have hT : F.ME.T ≤ l.T := add_le_add (add_le_add le_rfl s) a
  have hSA : F.CL.S+F.CL.A ≤ l.S+l.A := add_le_add (add_le_add le_rfl s) (add_le_add le_rfl a)
  have hR := IndexMoment.moment_of_tail_units LedgerInputs.publishedChannels_enclosed IndexMoment.certified_tail_units
  have h := F.powerSavingBound_at_jointTheta (l := l) close st br hT hR hSA JA
    (F.sharpFirstTerms (F.sharpFibreMoments_of_models hm)) (F.fixedEnvelopeEnergies hfix) (F.envelopeEnergies hu)
  exact ⟨h,Target.sarkozyBound_mono (ε₁:=Target.epsPaper) (by norm_num [Target.epsPaper]) h⟩

/-- A strict closing below one at the paper's decay and density exponent
remains available for every joint allocation within the certified headroom. -/
theorem bounds_of_selected_joint_headroom (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle)
    (A : LocalInputs) (I : Repair.PrefixFamily w m f A) (G : Repair.Refinement I.toFamily)
    (P : Repair.MiddleComplementBounds G LedgerInputs.publishedChannels)
    (bmor : Target.BMOR) (anchor : StagePrice.AnchorCharges) (t : ℝ) (ht : Sarkozy.closingCap+t ≤ 1) :
    let H := P.toPrefixBounds.toComplementBounds
    let SI := Repair.summability H
    let F := withAtomPrices (Repair.physical H SI) (Repair.atomPrices H SI)
    JointAllocation F.toData ((LedgerInputs.ledger LedgerInputs.publishedChannels).jointConstant+t) →
    F.SharpFibreModels → F.FixedTerms → F.UniformTerms →
      Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) :=
  bounds_of_selected_joint_price w m f A I G P bmor anchor _
    (jointTheta_lt_with_headroom _ (LedgerInputs.ledger_bounds LedgerInputs.publishedChannels_enclosed) t ht)

/-- The same structural, energy, stage, and histogram inputs suffice when
the joint allocation uses the proved allowance of two parts per billion. -/
theorem bounds_of_selected_joint_allowance (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle)
    (A : LocalInputs) (I : Repair.PrefixFamily w m f A) (G : Repair.Refinement I.toFamily)
    (P : Repair.MiddleComplementBounds G LedgerInputs.publishedChannels)
    (bmor : Target.BMOR) (anchor : StagePrice.AnchorCharges) :
    let H := P.toPrefixBounds.toComplementBounds
    let SI := Repair.summability H
    let F := withAtomPrices (Repair.physical H SI) (Repair.atomPrices H SI)
    JointAllocation F.toData ((LedgerInputs.ledger LedgerInputs.publishedChannels).jointConstant+jointAllowance) →
    F.SharpFibreModels → F.FixedTerms → F.UniformTerms →
      Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) :=
  bounds_of_selected_joint_headroom w m f A I G P bmor anchor jointAllowance (by norm_num [Sarkozy.closingCap,jointAllowance])

/-- The singleton exterior variance route has 113 parts per billion of
headroom above the published joint constant, at both stated power savings. -/
theorem bounds_of_selected_singleton_exterior (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle)
    (A : LocalInputs) (I : Repair.PrefixFamily w m f A) (G : Repair.Refinement I.toFamily)
    (P : Repair.MiddleComplementBounds G LedgerInputs.publishedChannels)
    (bmor : Target.BMOR) (anchor : StagePrice.AnchorCharges) :
    let H := P.toPrefixBounds.toComplementBounds
    let SI := Repair.summability H
    let F := withAtomPrices (Repair.physical H SI) (Repair.atomPrices H SI)
    JointAllocation F.toData ((LedgerInputs.ledger LedgerInputs.publishedChannels).jointConstant+singletonExteriorAllowance) →
    F.SharpFibreModels → F.FixedTerms → F.UniformTerms →
      Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) :=
  bounds_of_selected_joint_headroom w m f A I G P bmor anchor singletonExteriorAllowance
    (by norm_num [Sarkozy.closingCap,singletonExteriorAllowance])

end Sarkozy.RecordInduction.Selected
