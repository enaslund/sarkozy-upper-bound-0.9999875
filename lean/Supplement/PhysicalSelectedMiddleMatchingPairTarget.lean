module

public import Supplement.PhysicalSelectedMiddleMatchingPairRemainder

/-! The full physical CP4 pair word at either orientation, keeping the
matching leading variance cost and charging the precise product remainder. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.Allocation Sarkozy.ClassData
  Sarkozy.MiddleRefinement Sarkozy.MiddleComparison Sarkozy.SignedComponents Sarkozy.Labellings Sarkozy.SignedDecomp
  Sarkozy.SignedEstimates Sarkozy.MiddleRecords Sarkozy.ComparisonLawPaper Sarkozy.Envelopes Sarkozy.EnvelopeSteps ChosenMiddle MatchingPair

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def PairComparison (w : Target.Weil) (b c : Blk) (s t : Bool) (α β : ℝ)
    (Z : SlotMeasure (Label b)) (W : SlotMeasure (Label c)) : Prop :=
  ∀ (E : Type) [Fintype E] [DecidableEq E] (ON O : SlotMeasure E), reservedCut.Bracket ON O ON →
  ∀ G : (∀j,pairFam (Label b×Label c) E j)→ℝ,
    |jointEnergy (binary Z W) O G-(α*β)*jointEnergy (wordLaw w b c s t 0) O G| ≤
      remPolynomial b c α β*jointEnergy (pairDiagonal w b c s t) ON G ∧
    ((∀k,slotPush (slotEquiv k) O=O) → |jointEnergy (binary Z W) O G| ≤
      (α*β)*jointEnergy (varianceLaw w b c s t) ON G+remPolynomial b c α β*jointEnergy (pairDiagonal w b c s t) ON G)

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A)
local notation "I₀" => U.toPrefix (hMR:=hMR) (hFour:=hFour) prices

/-- Each choice of two middle blocks has two injective selectors for its actual
CP4 constructors, simultaneous in all four orientation words and in every
bracketed exterior. The unaveraged leading-plus-remainder price applies to the
invariant exterior branch. -/
theorem actual_cp4_matching_pair {G : Refinement (I₀).toFamily} {d : LedgerInputs.Channel→ℝ}
    (H : ComplementBounds (I:=(I₀).toFamily) (prefixOnly (I:=I₀) G) d)
    (L : ℕ) (b c : Blk) (i j : Fin 33) (hb : blockSite b=.inl i) (hc : blockSite c=.inl j) :
    let a : ScaleAtom L := .inl (.inr b)
    let e : ScaleAtom L := .inl (.inr c)
    let CL := (productionData H).CL
    ∃ tagB : Fin 2 ↪ _, ∃tagC : Fin 2 ↪ _,∀s t : Bool,
      CL.D L a (tagB (orientation s)) .skew=diagonal hW b s ∧
      CL.D L e (tagC (orientation t)) .skew=diagonal hW c t ∧
      PairComparison hW b c s t (meanMatchingResources hW L a).1 (meanMatchingResources hW L e).1
        (changePart .skew (CL.Δ L a (tagB (orientation s)))) (changePart .skew (CL.Δ L e (tagC (orientation t)))) := by
  let a : ScaleAtom L := .inl (.inr b)
  let e : ScaleAtom L := .inl (.inr c)
  obtain ⟨tb,hB⟩:=selected_arm_brackets U H L b i hb
  obtain ⟨tc,hC⟩:=selected_arm_brackets U H L c j hc
  refine ⟨tb,tc,fun s t=>⟨(hB s).1,(hC t).1,?_⟩⟩
  intro E _ _ ON O hO f
  exact ⟨pair_remainder hW b c s t _ _ _ _ (hB s).2 (hC t).2 ON O hO f,
    fun hI=>pair_total hW b c s t (meanResources_order hW L a).1 (meanResources_order hW L e).1
      _ _ (hB s).2 (hC t).2 ON O hO hI f⟩

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
