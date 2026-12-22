module

public import Supplement.RepairSummabilityPrefix
public import Supplement.RepairSummabilityClique

/-! Separate the four complementary budget estimates into the proved tail and
clique reserves and the prices on the middle blocks. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.CancellationSteps Sarkozy.BlockSpecPaper
  Sarkozy.FirstStagePaper Sarkozy.BlockAnchor Sarkozy.MainAnchor Sarkozy.TheoremCBlock
  Sarkozy.RecordExpansion Sarkozy.EnvelopesPaper Sarkozy.RecordInduction.BlockClosing
open Sarkozy.MainFinalF1c (tailStTC tailAtTC)

noncomputable def middleSum (L : ℕ) (f : ScaleAtom L → ℝ) : ℝ := by
  classical
  exact ∑ b : Blk, if Sum.inl (.inr b) ∈ otherAtoms L then f (.inl (.inr b)) else 0

theorem otherPrefixSum_eq (L : ℕ) (f : ScaleAtom L → ℝ) :
    otherPrefixSum L f = (∑ q : PrefixCoord, f (.inl (.inl q))) + middleSum L f := by
  classical
  have h (q : PrefixCoord) : (.inl (.inl q) : ScaleAtom L) ∈ otherAtoms L := by
    simp [otherAtoms, upperAtom]
  unfold otherPrefixSum
  rw [Fintype.sum_sum_type]
  simp only [h, ↓reduceIte]
  rfl

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A}

def keepBlock (L : ℕ) : ScaleAtom L → Bool
  | .inl (.inr _) => true
  | _ => false

noncomputable def blockRefinement (G : Refinement I.toFamily) : Refinement I.toFamily :=
  G.restrictAtoms fun L b => keepBlock L b

/-- The reserves are the actual tail bounds and the clique ceilings for the chosen deletion. -/
structure MiddleComplementBounds (G : Refinement I.toFamily) (d : LedgerInputs.Channel → ℝ) : Prop where
  sym : ∀ L, (12/2^70 + middleSum L (symTotal (I.toFamily.comparison.π L))) + tailStTC ≤ d .sym
  skew : ∀ L, (skewReserve I.sixQueries + middleSum L (skewTotal (I.toFamily.comparison.π L))) + tailAtTC ≤ d .skew
  left : ∀ L, (12/2^70 + middleSum L (G.priceL L)) + (tailStTC + tailAtTC) ≤ d .matching
  right : ∀ L, (12/2^70 + middleSum L (G.priceR L)) + (tailStTC + tailAtTC) ≤ d .matching

attribute [local irreducible] otherAtoms

theorem MiddleComplementBounds.toPrefixBounds {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
    (H : MiddleComplementBounds G d) : PrefixComplementBounds (blockRefinement G) d := by
  classical
  have eqBlock (L : ℕ) (b : Blk) := G.prices_preserved
    (fun L b => keepBlock L b) (L := L) (b := .inl (.inr b)) (by rfl)
  have eqClique (L : ℕ) (q : PrefixCoord) := G.prices_unreplaced
    (fun L b => keepBlock L b) (L := L) (b := .inl (.inl q)) (by simp [keepBlock])
  constructor <;> intro L <;> rw [otherPrefixSum_eq]
  · exact (add_le_add (add_le_add (clique_total I L) le_rfl) le_rfl).trans (H.sym L)
  · exact (add_le_add (add_le_add (clique_skew_total I L) le_rfl) le_rfl).trans (H.skew L)
  · simp only [blockRefinement, fun q => (eqClique L q).1, middleSum,
      fun b => (eqBlock L b).1]
    exact (add_le_add (add_le_add (clique_combined_total I L) le_rfl) le_rfl).trans (H.left L)
  · simp only [blockRefinement, fun q => (eqClique L q).2, middleSum,
      fun b => (eqBlock L b).2]
    exact (add_le_add (add_le_add (clique_combined_total I L) le_rfl) le_rfl).trans (H.right L)

end Sarkozy.RecordInduction.Selected.Repair
