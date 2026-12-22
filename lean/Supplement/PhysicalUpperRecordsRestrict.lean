module

public import Sarkozy.EnvelopesPaper.Matching

/-! Restrict a Gram refinement to a chosen set of atoms. At every other atom
the two matching prices equal the sum of the two comparison prices. -/

@[expose] public section

open Finset
namespace Sarkozy.EnvelopesPaper.EnvelopeRefinement

open Sarkozy.TheoremC Sarkozy.TheoremCBlock Sarkozy.BlockFrame Sarkozy.RecordExpansion

variable {a : ℝ}
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {m₀ : J₀ → ℕ} [∀ i, NeZero (m₀ i)]
  {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blk : J₀ → Bk}
  {J : ℕ → Type} [∀ L, Fintype (J L)] {p : ∀ L, J L → ℕ}
  [∀ L j, NeZero (p L j)]
  {S₀ : Bk → ℝ} {pp ep : J₀ → ℕ} {E : Type} {Q : Queries E} {R : Reference m₀ blk}
  {FS : FirstStage a m₀ blk p S₀ R}


variable {GB : GramBracket a m₀ blk p S₀ FS} {CL : ComparisonLaw a m₀ blk p S₀ pp ep Q FS}
  (G : EnvelopeRefinement GB CL) (keep : ∀ L, BlockAtom Bk J L → Prop) [∀ L b, Decidable (keep L b)]

noncomputable def restrictAtoms : EnvelopeRefinement GB CL where
  repl L b := if keep L b then G.repl L b else ∅
  IK := G.IK
  IKFintype := G.IKFintype
  kL L b i := if keep L b then G.kL L b i else 0
  kR L b i := if keep L b then G.kR L b i else 0
  kL_nonneg L b i := by split <;> first | exact G.kL_nonneg _ _ _ | exact le_rfl
  kR_nonneg L b i := by split <;> first | exact G.kR_nonneg _ _ _ | exact le_rfl
  κK := G.κK
  κK_pos := G.κK_pos
  κK_diag := G.κK_diag
  bracket L b := by
    by_cases hb : keep L b
    · simpa only [hb, ↓reduceIte] using G.bracket L b
    · simp only [hb, ↓reduceIte, zero_smul, sum_const_zero, sum_empty, add_zero]
      exact GB.bracket L b


theorem prices_unreplaced {L : ℕ} {b : BlockAtom Bk J L} (hb : ¬keep L b) :
    (G.restrictAtoms keep).priceL L b = symTotal (CL.π L) b + skewTotal (CL.π L) b ∧
    (G.restrictAtoms keep).priceR L b = symTotal (CL.π L) b + skewTotal (CL.π L) b := by
  rw [priceL, priceR, otherPrice_eq]
  simp [restrictAtoms, hb]

theorem prices_preserved {L : ℕ} {b : BlockAtom Bk J L} (hb : keep L b) :
    (G.restrictAtoms keep).priceL L b = G.priceL L b ∧ (G.restrictAtoms keep).priceR L b = G.priceR L b := by
  simp only [priceL, priceR, otherPrice, restrictAtoms, hb, ↓reduceIte]
  exact ⟨rfl, rfl⟩

end Sarkozy.EnvelopesPaper.EnvelopeRefinement
