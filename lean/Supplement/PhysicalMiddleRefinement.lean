module

public import Supplement.RepairSummabilityMiddle

/-! On the fixed prefix the first-stage, comparison and Gram laws do not depend
on the tail scale. The matching proof on a middle block therefore needs a
single signed Gram bracket on its actual label space. Extend those brackets
to all scales and use the ordinary Gram bracket at the other atoms. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.Selected.Repair

open Sarkozy.TheoremC Sarkozy.TheoremCBlock Sarkozy.BlockFrame Sarkozy.PartVLaws Sarkozy.PartV
  Sarkozy.RecordExpansion Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.CancellationSteps
  Sarkozy.BlockAnchor Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.EnvelopesPaper
  Sarkozy.RecordInduction.BlockClosing

/-- The replaced comparison records and the additional side diagonals of the
matching bracket at a single atom. -/
structure AtomRefinement {X T : Type} [Fintype X] [DecidableEq X] [DecidableEq T]
    (N lam : SlotMeasure X) (change : T → SlotMeasure X) where
  repl : Finset T
  K : Type
  [finiteK : Fintype K]
  left : K → ℝ
  right : K → ℝ
  left_nonneg : ∀ i, 0 ≤ left i
  right_nonneg : ∀ i, 0 ≤ right i
  diag : K → SlotMeasure X
  positive : ∀ i, IsPositiveRecord (diag i)
  diagonal : ∀ i, IsDiagonalAt reservedCut (diag i)
  bracket : reservedCut.Bracket (N + ∑ i, left i • diag i)
    (lam + ∑ t ∈ repl, change t) (N + ∑ i, right i • diag i)

attribute [instance] AtomRefinement.finiteK

noncomputable def AtomRefinement.ofGram {X T : Type} [Fintype X] [DecidableEq X] [DecidableEq T]
    {N lam : SlotMeasure X} (change : T → SlotMeasure X) (h : reservedCut.Bracket N lam N) :
    AtomRefinement N lam change where
  repl := ∅
  K := Empty
  left i := i.elim
  right i := i.elim
  left_nonneg i := i.elim
  right_nonneg i := i.elim
  diag i := i.elim
  positive i := i.elim
  diagonal i := i.elim
  bracket := by simpa only [Finset.univ_eq_empty, sum_empty, add_zero] using h

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (I : PrefixFamily hW hMR hFour A)

noncomputable abbrev PhysicalAtomRefinement (L : ℕ) (b : ScaleAtom L) :=
  AtomRefinement ((gram hW hMR hFour A).N L b)
    ((firstStagePaper blockMap decay (paperSelAt (paperAtomMap blockMap) decay)
      hW (spec A hW) (TailCorrCore.tailInputsCorr hW hMR hFour) firstInputs).lam L b)
    (I.toFamily.comparison.Δ L b)

/-- One bracket for each middle block of the physical prefix. -/
noncomputable abbrev MiddleRefinements :=
  ∀ b : Blk, (blockSite b).isLeft → AtomRefinement
    ((gram hW hMR hFour A).N 0 (.inl (.inr b)))
    ((firstStagePaper blockMap decay (paperSelAt (paperAtomMap blockMap) decay)
      hW (spec A hW) (TailCorrCore.tailInputsCorr hW hMR hFour) firstInputs).lam 0 (.inl (.inr b)))
    (I.toFamily.comparison.Δ 0 (.inl (.inr b)))

noncomputable def middleAtBlock (R : MiddleRefinements I) (b : Blk) :
    PhysicalAtomRefinement I 0 (.inl (.inr b)) :=
  if h : (blockSite b).isLeft then R b h
  else AtomRefinement.ofGram _ ((gram hW hMR hFour A).bracket 0 (.inl (.inr b)))

noncomputable def middleAtScale (R : MiddleRefinements I) (L : ℕ) :
    (b : ScaleAtom L) → PhysicalAtomRefinement I L b
  | .inl (.inr b) => middleAtBlock I R b
  | .inl (.inl q) => AtomRefinement.ofGram _ ((gram hW hMR hFour A).bracket L (.inl (.inl q)))
  | .inr j => AtomRefinement.ofGram _ ((gram hW hMR hFour A).bracket L (.inr j))

/-- Repeat each physical middle bracket at all scales. The two sides of
every other atom use the norm envelopes of all its comparison records. -/
noncomputable def refinementOfMiddle (R : MiddleRefinements I) : Refinement I.toFamily where
  repl L b := (middleAtScale I R L b).repl
  IK L b := (middleAtScale I R L b).K
  kL L b := (middleAtScale I R L b).left
  kR L b := (middleAtScale I R L b).right
  kL_nonneg L b := (middleAtScale I R L b).left_nonneg
  kR_nonneg L b := (middleAtScale I R L b).right_nonneg
  κK L b := (middleAtScale I R L b).diag
  κK_pos L b := (middleAtScale I R L b).positive
  κK_diag L b := (middleAtScale I R L b).diagonal
  bracket L b := (middleAtScale I R L b).bracket

/-- Prefix matching prices depend only on their block. -/
theorem refinementOfMiddle_prices (R : MiddleRefinements I) (L : ℕ) (b : Blk) :
    (refinementOfMiddle I R).priceL L (.inl (.inr b)) =
      (refinementOfMiddle I R).priceL 0 (.inl (.inr b)) ∧
    (refinementOfMiddle I R).priceR L (.inl (.inr b)) =
      (refinementOfMiddle I R).priceR 0 (.inl (.inr b)) :=
  ⟨rfl, rfl⟩

/-- A physical block lies outside the upper atoms precisely when its site
is one of the 33 middle pieces. -/
theorem block_mem_other_iff (L : ℕ) (b : Blk) :
    (.inl (.inr b) : ScaleAtom L) ∈ otherAtoms L ↔ (blockSite b).isLeft := by
  classical
  have hc (x : ScaleAtom L) : x ∈ otherAtoms L ↔ ¬ ∃ u : UpperPrice.UpperBlock, upperAtom L u = x := by
    unfold otherAtoms
    simp only [mem_compl, mem_map, mem_univ, true_and]
  rw [hc]
  cases hs : blockSite b with
  | inl i =>
    simp only [Sum.isLeft_inl, iff_true]
    rintro ⟨u, hu⟩
    have hb : u.2.val = b := Sum.inr_injective (Sum.inl_injective hu)
    have hsite := site u
    rw [hb, hs] at hsite
    contradiction
  | inr i =>
    simp only [Sum.isLeft_inr, Bool.false_eq_true, iff_false, not_not]
    exact ⟨⟨i, b, mem_filter.mpr ⟨mem_univ _, hs⟩⟩, rfl⟩

/-- Sum of a block price only over the middle sites in the fixed partition. -/
noncomputable def middleBlockSum (f : Blk → ℝ) : ℝ :=
  ∑ b ∈ univ.filter (fun b : Blk => (blockSite b).isLeft), f b

theorem middleSum_eq_blockSum (L : ℕ) (f : ScaleAtom L → ℝ) :
    middleSum L f = middleBlockSum (fun b => f (.inl (.inr b))) := by
  classical
  simp only [middleSum, middleBlockSum, sum_filter, block_mem_other_iff]

/-- The four finite budgets of the block records. For comparison the summands
are the physical atom prices. For matching the summands are the two costs of
the single middle-block refinement, evaluated on the fixed prefix. -/
structure FixedMiddleBudgets (R : MiddleRefinements I) (d : LedgerInputs.Channel → ℝ) : Prop where
  sym : (12 / 2 ^ 70 + middleBlockSum I.toFamily.symPrice) + MainFinalF1c.tailStTC ≤ d .sym
  skew : (skewReserve I.sixQueries + middleBlockSum I.toFamily.skewPrice) + MainFinalF1c.tailAtTC ≤ d .skew
  left : (12 / 2 ^ 70 + middleBlockSum (fun b => (refinementOfMiddle I R).priceL 0 (.inl (.inr b)))) +
    (MainFinalF1c.tailStTC + MainFinalF1c.tailAtTC) ≤ d .matching
  right : (12 / 2 ^ 70 + middleBlockSum (fun b => (refinementOfMiddle I R).priceR 0 (.inl (.inr b)))) +
    (MainFinalF1c.tailStTC + MainFinalF1c.tailAtTC) ≤ d .matching

theorem FixedMiddleBudgets.toMiddleComplementBounds {R : MiddleRefinements I} {d : LedgerInputs.Channel → ℝ}
    (h : FixedMiddleBudgets I R d) : MiddleComplementBounds (refinementOfMiddle I R) d := by
  constructor <;> intro L <;> rw [middleSum_eq_blockSum]
  · exact h.sym
  · exact h.skew
  · exact h.left
  · exact h.right

end Sarkozy.RecordInduction.Selected.Repair
