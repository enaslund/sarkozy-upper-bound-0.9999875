module

public import Supplement.PhysicalSelectedFiniteUpperSignedPackets

/-! The individual positive middle rows in the even CP4 comparison envelope.
An unchanged matching arm comes from the first-stage Gram background. A changed
fold or matching arm comes from the skew comparison packet. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.BlockFrame Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.MainTarget
  Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion
  Sarkozy.RecordInduction.Production Sarkozy.Variance Sarkozy.FirstStagePaper Sarkozy.MiddleRefinement
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.TheoremCBlock ChosenMiddle

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

theorem middleSite_has_block {L : ℕ} (a : ScaleAtom L) (h : a∈middleSites L) :
    ∃ b i,a=blockEmbedding L b ∧ blockSite b=.inl i := by
  obtain ⟨hb,hu⟩ := mem_sdiff.mp (show a∈blockSites L \ sites L from h)
  obtain ⟨b,_,rfl⟩ := mem_map.mp (show a∈univ.map (blockEmbedding L) from hb)
  cases hs : blockSite b with
  | inl i => exact ⟨b,i,rfl,hs⟩
  | inr i =>
    let u : UpperPrice.UpperBlock := ⟨i,b,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
    exact False.elim (hu (mem_map.mpr ⟨u,mem_univ _,rfl⟩))

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

local notation "D" => productionData H
local notation "AtomLaw" => TheoremCBlock.AtomMeasure paperM0 (paperAtomMap blockMap) paperTail
local notation "Fₗ" => blockLift paperM0 (paperAtomMap blockMap) paperTail

noncomputable def middleSlotRate (w : Target.Weil) (L : ℕ) (a : ScaleAtom L) :
    Option ChangeType → MeanSupport.Coarse → ℝ
  | none,.inactive | none,.generic => 1
  | none,.matching => (meanMatchingResources w L a).2
  | some .skew,.matching | some .skew,.fold => (meanMatchingResources w L a).1
  | _,_ => 0

theorem middleSlotRate_nonneg (w : Target.Weil) (L : ℕ) (a : ScaleAtom L) (e : Option ChangeType) (c : MeanSupport.Coarse) :
    0 ≤ middleSlotRate w L a e c := by
  have h := meanResources_order w L a
  cases e with
  | none => cases c <;> first | exact zero_le_one | exact le_rfl | exact h.2.1.trans h.2.2
  | some e => cases e <;> cases c <;> first | exact le_rfl | exact h.1

/-- The energies for a single middle shape, before its two orientations have
been expanded. Outside the middle only the inactive shape is admissible. -/
noncomputable def rawSlot (left : Bool) (L : ℕ) (a : ScaleAtom L) (e : Option ChangeType)
    (c : MeanSupport.Coarse) : AtomLaw L a := open Classical in
  if a∈middleSites L then middleSlotRate hW L a e c • ∑j,meanOrientedRecord U g H left L a c j
  else if c=.inactive then
    match e with
    | none => (D).R.law paperTail L a
    | some x => if a∈sites L then fullPacket H L a x else 0
  else 0

theorem rawSlot_positive (left : Bool) (L : ℕ) (a : ScaleAtom L) (e : Option ChangeType) (c : MeanSupport.Coarse) :
    reservedCut.Positive (rawSlot U g H left L a e c) := by
  classical
  have hp (j : Fin 2) : reservedCut.Positive (meanOrientedRecord U g H left L a c j) := by
    cases c with
    | matching => exact meanNativeDiagonal_positive hW L false j a
    | fold => exact meanNativeDiagonal_positive hW L true j a
    | inactive => simp only [meanOrientedRecord];split_ifs <;> first | exact (D).law_positive (Or.inr (Or.inr rfl)) L a | exact Variance.positive_zero _
    | generic => simp only [meanOrientedRecord];split_ifs <;> first | exact selectedMeanLetter_pos U g H true left L a .gpol | exact Variance.positive_zero _
  unfold rawSlot
  by_cases h : a∈middleSites L
  · rw [ite_eq_left h]
    exact (ReflectionCut.Positive.sum univ (fun j _ => hp j)).smul (middleSlotRate_nonneg hW L a e c)
  · rw [ite_eq_right h]
    by_cases hc : c=.inactive
    · rw [ite_eq_left hc]
      cases e with
      | none => exact (D).law_positive (Or.inr (Or.inr rfl)) L a
      | some x => split_ifs <;> first | exact fullPacket_positive H L a x | exact Variance.positive_zero _
    · rw [ite_eq_right hc];exact Variance.positive_zero _

private theorem sum_coarse {Z : Type} [AddCommMonoid Z] (f : MeanSupport.Coarse → Z) :
    (∑c,f c)=f .inactive+f .generic+f .matching+f .fold := by
  have h : (univ : Finset MeanSupport.Coarse)={.inactive,.generic,.matching,.fold} := by decide
  simp [h,add_assoc]

theorem unchanged_middle (left : Bool) (L : ℕ) (a : ScaleAtom L) (h : a∈middleSites L) :
    (∑c,rawSlot U g H left L a none c)=(D).GB.N₀ L a := by
  classical
  obtain ⟨b,i,rfl,hs⟩ := middleSite_has_block a h
  let K := jointFrame b i (blockNonempty hW b)
  let μ : SlotMeasure (PartV.BlockLabel (primes b)) := (D).R.law paperTail L (.inl (.inr b))
  let N : SlotMeasure (PartV.BlockLabel (primes b)) := (D).GB.N₀ L (.inl (.inr b))
  have mat : (∑j,meanNativeDiagonal hW L false j (blockEmbedding L b)) =
      jointMatchingDiag b i (blockNonempty hW b) univ := by
    change (∑j,meanNativeDiagonal hW L false j (.inl (.inr b)))=_
    simp only [meanNativeDiagonal,hs,Bool.false_eq_true,ite_false,jointMatchingDiag]
    exact sum_congr rfl fun j _ => matchingSide_eq_diag b i (blockNonempty hW b) j
  have eq := mean_invariant_matching hW b i
  have pin := physical_middle_gram_increment U H L b i hs
  have ref : (∑j,meanOrientedRecord U g H left L (blockEmbedding L b) .inactive j)=(D).R.law paperTail L (blockEmbedding L b) := by simp [meanOrientedRecord]
  have gen : (∑j,meanOrientedRecord U g H left L (blockEmbedding L b) .generic j)=K.P⁻¹ • K.Gpol := by
    simp only [meanOrientedRecord]
    simp
    change selectedMeanLetter U g H true left L (.inl (.inr b)) .gpol=_
    simp only [selectedMeanLetter,hs,ite_true,allocatedMeanLetter,actualMeanLetter,K]
  rw [sum_coarse]
  simp only [rawSlot,ite_eq_left h,middleSlotRate,zero_smul,add_zero,one_smul,ref,gen]
  let arm : SlotMeasure (PartV.BlockLabel (primes b)) :=
    ∑j,meanNativeDiagonal hW L false j (.inl (.inr b))
  let budget := (meanMatchingResources hW L (.inl (.inr b))).2
  change μ+(1:ℝ) • (K.P⁻¹ • K.Gpol)+budget • arm=N
  rw [one_smul]
  change arm=jointMatchingDiag b i (blockNonempty hW b) univ at mat
  rw [mat]
  simp only [budget,meanMatchingResources,hs]
  rw [←eq]
  change μ+K.P⁻¹ • K.Gpol+
    (K.P⁻¹ • K.Eadd+K.P⁻¹ • K.Hdiag)=_
  change N-μ=K.P⁻¹ • (K.Eadd+K.Gpol+K.Hdiag) at pin
  rw [sub_eq_iff_eq_add.mp pin]
  simp only [smul_add]
  abel

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
