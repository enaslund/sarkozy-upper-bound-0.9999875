module

public import Supplement.RepairSummability

/-! For the concrete tail law the complementary budgets reduce to sums over
prefix atoms. Both matching envelopes retain the comparison records on the tail. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.Selected.Repair

open Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.CancellationSteps Sarkozy.BlockSpecPaper
  Sarkozy.FirstStagePaper Sarkozy.BlockAnchor Sarkozy.MainAnchor Sarkozy.TheoremCBlock
  Sarkozy.RecordExpansion Sarkozy.EnvelopesPaper Sarkozy.RecordInduction.BlockClosing
open Sarkozy.MainFinalF1c (tailStTC tailAtTC)

/-- Sum over just the square-clique and middle atoms of the prefix. -/
noncomputable def otherPrefixSum (L : ℕ) (f : ScaleAtom L → ℝ) : ℝ := by
  classical
  exact ∑ β : PaperAtom Blk, if Sum.inl β ∈ otherAtoms L then f (.inl β) else 0

theorem sum_otherAtoms_eq (L : ℕ) (f : ScaleAtom L → ℝ) :
    ∑ b ∈ otherAtoms L, f b = otherPrefixSum L f + ∑ j : PaperJt L, f (.inr j) := by
  classical
  have hm (j : PaperJt L) : Sum.inr j ∈ otherAtoms L := by
    simp [otherAtoms, upperAtom]
  calc
    _ = ∑ b : ScaleAtom L, if b ∈ otherAtoms L then f b else 0 := by
      rw [sum_ite_mem, univ_inter]
    _ = _ := by rw [Fintype.sum_sum_type]; simp only [hm, ↓reduceIte]; rfl

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A}

/-- Four prefix budgets with explicit numeric reserves for the physical tail. -/
structure PrefixComplementBounds (G : Refinement I.toFamily) (d : LedgerInputs.Channel → ℝ) : Prop where
  sym : ∀ L, otherPrefixSum L (symTotal (I.toFamily.comparison.π L)) + tailStTC ≤ d .sym
  skew : ∀ L, otherPrefixSum L (skewTotal (I.toFamily.comparison.π L)) + tailAtTC ≤ d .skew
  left : ∀ L, otherPrefixSum L (G.priceL L) + (tailStTC + tailAtTC) ≤ d .matching
  right : ∀ L, otherPrefixSum L (G.priceR L) + (tailStTC + tailAtTC) ≤ d .matching

theorem PrefixComplementBounds.toComplementBounds {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
    (H : PrefixComplementBounds G d) : ComplementBounds (prefixOnly G) d := by
  have hS (L : ℕ) : ∑ j : PaperJt L, symTotal (I.toFamily.comparison.π L) (.inr j) ≤ tailStTC :=
    I.toFamily.tailS L
  have hA (L : ℕ) : ∑ j : PaperJt L, skewTotal (I.toFamily.comparison.π L) (.inr j) ≤ tailAtTC :=
    I.toFamily.tailA L
  have hT (L : ℕ) : ∑ j : PaperJt L, (symTotal (I.toFamily.comparison.π L) (.inr j) +
      skewTotal (I.toFamily.comparison.π L) (.inr j)) ≤ tailStTC + tailAtTC := by
    rw [sum_add_distrib]
    exact add_le_add (hS L) (hA L)
  have eqPre (L : ℕ) (β : PaperAtom Blk) := G.prices_preserved
    (fun _ b => b.isLeft) (L := L) (b := .inl β) (by rfl)
  have eqTail (L : ℕ) (j : PaperJt L) := G.prices_unreplaced
    (fun _ b => b.isLeft) (L := L) (b := .inr j) (by simp)
  constructor <;> intro L <;> rw [sum_otherAtoms_eq]
  · exact (add_le_add le_rfl (hS L)).trans (H.sym L)
  · exact (add_le_add le_rfl (hA L)).trans (H.skew L)
  · have he : otherPrefixSum L ((prefixOnly G).priceL L) = otherPrefixSum L (G.priceL L) := by
      simp only [otherPrefixSum, prefixOnly, fun β => (eqPre L β).1]
    rw [he]
    exact (add_le_add le_rfl ((sum_congr rfl (fun j _ => (eqTail L j).1)).trans_le (hT L))).trans (H.left L)
  · have he : otherPrefixSum L ((prefixOnly G).priceR L) = otherPrefixSum L (G.priceR L) := by
      simp only [otherPrefixSum, prefixOnly, fun β => (eqPre L β).2]
    rw [he]
    exact (add_le_add le_rfl ((sum_congr rfl (fun j _ => (eqTail L j).2)).trans_le (hT L))).trans (H.right L)

end Sarkozy.RecordInduction.Selected.Repair
