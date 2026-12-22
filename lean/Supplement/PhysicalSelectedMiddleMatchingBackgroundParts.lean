module

public import Supplement.PhysicalSelectedMiddleMatchingProductionBackground
public import Supplement.PhysicalSelectedJointMeanLetters

/-! The genuine positive reference, invariant and generic pieces of the
paper's middle-block Gram background. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.TheoremC Sarkozy.TheoremCBlock Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords
  Sarkozy.BlockSpecPaper Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.FirstStagePaper Sarkozy.BlockAnchor Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison Sarkozy.ClassData
  Sarkozy.MiddleRefinement Sarkozy.MiddleComparison Sarkozy.EnvelopeSteps Sarkozy.Envelopes ChosenMiddle MatchingPair

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

local notation "blocks" => paperAtomMap blockMap

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A)
variable {G : Refinement (U.toPrefix (hMR:=hMR) (hFour:=hFour) prices).toFamily} {d : LedgerInputs.Channel→ℝ}
  (H : ComplementBounds (I:=(U.toPrefix (hMR:=hMR) (hFour:=hFour) prices).toFamily)
    (prefixOnly (I:=U.toPrefix (hMR:=hMR) (hFour:=hFour) prices) G) d)
local notation "D" => productionData H

noncomputable def matchingPart (w : Target.Weil) (L : ℕ) : (a : ScaleAtom L)→AtomMeasure paperM0 blocks paperTail L a
  | .inl (.inr b) => match blockSite b with
    | .inl i => let f:=jointFrame b i (blockNonempty w b); f.P⁻¹ • (f.Eadd+f.Hdiag)
    | .inr _ => 0
  | .inl (.inl _) | .inr _ => 0

theorem matchingPart_positive (L : ℕ) (a : ScaleAtom L) : reservedCut.Positive (matchingPart hW L a) := by
  rcases a with (q|b)|j
  · exact Variance.positive_zero _
  · cases hs : blockSite b with
    | inl i =>
      simp only [matchingPart,hs,smul_add]
      exact (actualMeanLetter_positive hW hs .eadd).add (actualMeanLetter_positive hW hs .hdiag)
    | inr i => simp only [matchingPart,hs]; exact Variance.positive_zero _
  · exact Variance.positive_zero _

theorem genericPart_positive (L : ℕ) (a : ScaleAtom L) : reservedCut.Positive (genericPart hW L a) := by
  rcases a with (q|b)|j
  · exact Variance.positive_zero _
  · cases hs : blockSite b with
    | inl i =>
      simp only [genericPart,hs]
      exact actualMeanLetter_positive hW hs .gpol
    | inr i => simp only [genericPart,hs]; exact Variance.positive_zero _
  · exact Variance.positive_zero _

theorem invariant_eq (L : ℕ) (a : ScaleAtom L) :
    invariantPart U H L a=(D).R.law paperTail L a+matchingPart hW L a := by
  rcases a with (q|b)|j
  · simp only [invariantPart,genericPart,matchingPart,sub_zero,add_zero]; rfl
  · cases hs : blockSite b with
    | inl i => simpa only [matchingPart,hs] using invariant_middle U H L b i hs
    | inr i =>
      simpa only [invariantPart,genericPart,matchingPart,hs,sub_zero,add_zero] using upper_gram_eq U H L b i hs
  · simp only [invariantPart,genericPart,matchingPart,sub_zero,add_zero]; rfl

theorem background_eq (L : ℕ) (a : ScaleAtom L) :
    (D).GB.N₀ L a=(D).R.law paperTail L a+matchingPart hW L a+genericPart hW L a := by
  rw [←invariant_eq U H L a,invariantPart,sub_add_cancel]

theorem invariant_positive (L : ℕ) (a : ScaleAtom L) : reservedCut.Positive (invariantPart U H L a) := by
  rw [invariant_eq U H L a]
  exact ((D).law_positive (Or.inr (Or.inr rfl)) L a).add (matchingPart_positive L a)

private theorem push_sub_moves {X : Type} [Fintype X] (K M : SlotMeasure X) (k : Fin 6)
    (h : slotPush (slotEquiv k) K=K) (e : slotPush (slotEquiv k) M=M) :
    slotPush (slotEquiv k) (K-M)=K-M := by
  apply LinearMap.ext
  intro F
  exact congrArg₂ (·-·) (congrArg (fun P : SlotMeasure X=>P F) h) (congrArg (fun P : SlotMeasure X=>P F) e)

include U H in
theorem matchingPart_moves (L : ℕ) (a : ScaleAtom L) (k : Fin 6) :
    slotPush (slotEquiv k) (matchingPart hW L a)=matchingPart hW L a := by
  have he : matchingPart hW L a=invariantPart U H L a-(D).R.law paperTail L a := by
    rw [invariant_eq U H L a,add_sub_cancel_left]
  rw [he]
  exact push_sub_moves _ _ k (invariant_moves U H L a k) (production_reference_moves U H L a k)

include U H in
theorem genericPart_moves (L : ℕ) (a : ScaleAtom L) :
    slotPush (slotEquiv 1) (genericPart hW L a)=genericPart hW L a := by
  have he : genericPart hW L a=(D).GB.N₀ L a-invariantPart U H L a := by
    unfold invariantPart
    abel
  rw [he]
  exact push_sub_moves _ _ 1 (production_gram_moves U H L a) (invariant_moves U H L a 1)

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
