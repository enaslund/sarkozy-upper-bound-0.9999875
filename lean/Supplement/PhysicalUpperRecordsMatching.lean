module

public import Supplement.PhysicalUpperRecordsPaper
public import Supplement.PhysicalUpperRecordsRestrict

/-! The generic matching envelope on upper atoms. The complementary atoms use
their signed Gram refinements. Upper atoms use both halves of the same comparison
brackets and hence have the same price on the left and on the right. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.Selected.Repair

open Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.CancellationSteps Sarkozy.BlockSpecPaper
  Sarkozy.FirstStagePaper Sarkozy.GramBracketPaper Sarkozy.BlockAnchor Sarkozy.MainTarget Sarkozy.MainAnchor
  Sarkozy.TheoremC Sarkozy.TheoremCBlock Sarkozy.RecordExpansion Sarkozy.ComparisonLawPaper
  Sarkozy.BlockFrame Sarkozy.EnvelopesPaper Sarkozy.RecordInduction.BlockClosing

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (I : Family hW hMR hFour A)

noncomputable def gram (hW : Target.Weil) (hMR : Target.MovingRoot) (hFour : Target.FourCycle)
    (A : LocalInputs) :
    GramBracket decay paperM0 (paperAtomMap blockMap) paperTail (paperSelAt (paperAtomMap blockMap) decay)
      (firstStagePaper blockMap decay (paperSelAt (paperAtomMap blockMap) decay)
        hW (spec A hW) (TailCorrCore.tailInputsCorr hW hMR hFour) firstInputs) :=
  gramBracketPaper blockMap decay (paperSelAt (paperAtomMap blockMap) decay) hW (spec A hW)
    (TailCorrCore.tailInputsCorr hW hMR hFour) firstInputs (gramInputs A hW)
abbrev Refinement := EnvelopeRefinement (gram hW hMR hFour A) I.comparison

variable {I} (G : Refinement I)

/-- The atoms at which the comparison uses the supplied refinement. -/
def kept (L : ℕ) (b : ScaleAtom L) : Prop := b ∈ otherAtoms L

noncomputable instance (L : ℕ) (b : ScaleAtom L) : Decidable (kept L b) := Classical.propDecidable _

theorem kept_of_mem {L : ℕ} {b : ScaleAtom L} : b ∈ otherAtoms L → kept L b := id

/-- Keep the supplied matching refinement on the complementary atoms. On upper
atoms the Gram bracket itself is used with all comparison records retained. -/
noncomputable def onOthers : Refinement I :=
  G.restrictAtoms kept

private theorem mapped_outside_complement {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X ↪ Y) (x : X) : f x ∉ (univ.map f)ᶜ :=
  notMem_compl.mpr (mem_map.mpr ⟨x, mem_univ x, rfl⟩)

theorem upper_outside (L : ℕ) (b : UpperPrice.UpperBlock) : upperAtom L b ∉ otherAtoms L := by
  exact mapped_outside_complement (upperAtom L) b

-- Membership proofs below use the set symbolically. Normalizing its
-- complement would expand the full finite enumeration of paper blocks.
attribute [local irreducible] otherAtoms

theorem comparison_upper (I : Family hW hMR hFour A) (L : ℕ) (b : UpperPrice.UpperBlock) :
    symTotal (I.comparison.π L) (upperAtom L b) = I.symPrice b.2.val ∧
      skewTotal (I.comparison.π L) (upperAtom L b) = I.skewPrice b.2.val := ⟨rfl, rfl⟩

theorem matching_upper (L : ℕ) (b : UpperPrice.UpperBlock) :
    (onOthers (I := I) G).priceL L (upperAtom L b) = I.symPrice b.2.val + I.skewPrice b.2.val ∧
    (onOthers (I := I) G).priceR L (upperAtom L b) = I.symPrice b.2.val + I.skewPrice b.2.val := by
  have hc := comparison_upper I L b
  unfold onOthers
  simpa only [hc.1, hc.2] using G.prices_unreplaced
    kept (L := L) (b := upperAtom L b) (show ¬kept L (upperAtom L b) from upper_outside L b)

theorem matching_other {L : ℕ} {b : ScaleAtom L} (hb : kept L b) :
    (onOthers (I := I) G).priceL L b = G.priceL L b ∧ (onOthers (I := I) G).priceR L b = G.priceR L b :=
  by
    unfold onOthers
    exact G.prices_preserved kept (L := L) (b := b) hb

/-- The remaining budgets concern only the complementary physical atoms. -/
structure ComplementBounds (d : LedgerInputs.Channel → ℝ) : Prop where
  sym : ∀ L, (∑ b ∈ otherAtoms L, symTotal (I.comparison.π L) b) ≤ d .sym
  skew : ∀ L, (∑ b ∈ otherAtoms L, skewTotal (I.comparison.π L) b) ≤ d .skew
  left : ∀ L, ∑ b ∈ otherAtoms L, G.priceL L b ≤ d .matching
  right : ∀ L, ∑ b ∈ otherAtoms L, G.priceR L b ≤ d .matching

variable {G} {d : LedgerInputs.Channel → ℝ}

noncomputable def matchBudget (I : Family hW hMR hFour A) (d : LedgerInputs.Channel → ℝ) : ℝ :=
  d .matching + UpperPrice.upperSum I.symPrice + UpperPrice.upperSum I.skewPrice

theorem matching_total (H : ComplementBounds (I := I) G d) (L : ℕ) : (∑ b, (onOthers (I := I) G).priceL L b) ≤ matchBudget I d ∧
    (∑ b, (onOthers (I := I) G).priceR L b) ≤ matchBudget I d := by
  have h (price : ScaleAtom L → ℝ) (q : ScaleAtom L → ℝ)
      (hu : ∀ b : UpperPrice.UpperBlock, price (upperAtom L b) = I.symPrice b.2.val + I.skewPrice b.2.val)
      (ho : ∀ b ∈ otherAtoms L, price b = q b) (hq : ∑ b ∈ otherAtoms L, q b ≤ d .matching) :
      (∑ b, price b) ≤ matchBudget I d := by
    rw [matchBudget, add_assoc, ← upperSum_add]
    apply sum_atoms_le price (fun b => I.symPrice b + I.skewPrice b) _ (fun b => (hu b).le)
    exact (sum_congr rfl ho).trans_le hq
  exact ⟨h _ _ (fun b => (matching_upper (I := I) G L b).1) (fun b hb => (matching_other (I := I) G (L := L) (b := b) (kept_of_mem (L := L) (b := b) hb)).1) (H.left L),
    h _ _ (fun b => (matching_upper (I := I) G L b).2) (fun b hb => (matching_other (I := I) G (L := L) (b := b) (kept_of_mem (L := L) (b := b) hb)).2) (H.right L)⟩

noncomputable def matching (H : ComplementBounds (I := I) G d) :
    MatchingEnvelopes decay paperM0 (paperAtomMap blockMap) paperTail (gram hW hMR hFour A) I.comparison :=
  (onOthers (I := I) G).toME decay (matchBudget I d)
  (fun L => (matching_total H L).1) (fun L => (matching_total H L).2)

theorem selection_nonneg (L : ℕ) (b : ScaleAtom L) : 0 ≤ atomSelection L b := by
  cases b with
  | inl β => exact zero_le_one.trans (one_le_paperSelAt _ (by norm_num [decay] : 0 ≤ decay) β)
  | inr j => exact Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem tail_stage (L : ℕ) (j : PaperJt L) :
    stagePrice _ (gram hW hMR hFour A) L (.inr j) = 0 := by
  unfold stagePrice TheoremCBlock.FirstStage.pvar TheoremCBlock.FirstStage.vprice
    TheoremCBlock.FirstStage.dprice TheoremCBlock.GramBracket.uprice
  have z (f : Empty → ℝ) : ∑ i, f i = 0 := sum_eq_zero fun i _ => i.elim
  change (∑ i : Empty, _) + (∑ i : Empty, _) + (∑ i : Empty, _) + (∑ i : Empty, _) = 0
  simp only [z, add_zero]

/-- CP8 is constructed from the two weighted price estimates. The tail stage is empty at the
published exponent, and CP6 now uses the same upper prices as CP4 on both sides. -/
noncomputable def physical (H : ComplementBounds (I := I) G d) (SI : SummabilityInputs paperPP paperEP (onOthers (I := I) G)) :
    PhysicalRecords hW hMR hFour (spec A hW) firstInputs (gramInputs A hW) where
  CL := I.comparison
  ME := matching H
  SM := summabilityOf (onOthers (I := I) G) (matchBudget I d)
    (fun L => (matching_total H L).1) (fun L => (matching_total H L).2)
    selection_nonneg (tail_stage (A := A) (hW := hW) (hMR := hMR) (hFour := hFour)) SI

theorem atomPrices (H : ComplementBounds (I := I) G d) (SI : SummabilityInputs paperPP paperEP (onOthers (I := I) G)) :
    AtomPrices (physical H SI) d I.symPrice I.skewPrice := by
  have left_eq (L : ℕ) (b : ScaleAtom L) :
      leftCost (physical H SI) L b = (onOthers (I := I) G).priceL L b := (onOthers (I := I) G).sum_cL_eq L b
  have right_eq (L : ℕ) (b : ScaleAtom L) :
      rightCost (physical H SI) L b = (onOthers (I := I) G).priceR L b := (onOthers (I := I) G).sum_cR_eq L b
  constructor
  · intro L b
    rw [left_eq, right_eq]
    exact ⟨le_rfl, le_rfl, (matching_upper (I := I) G L b).1.le, (matching_upper (I := I) G L b).2.le⟩
  · intro L
    refine ⟨H.sym L, H.skew L, ?_, ?_⟩
    · calc _ = ∑ b ∈ otherAtoms L, G.priceL L b :=
              sum_congr rfl fun b hb => (left_eq L b).trans (matching_other (I := I) G (L := L) (b := b) (kept_of_mem (L := L) (b := b) hb)).1
           _ ≤ _ := H.left L
    · calc _ = ∑ b ∈ otherAtoms L, G.priceR L b :=
              sum_congr rfl fun b hb => (right_eq L b).trans (matching_other (I := I) G (L := L) (b := b) (kept_of_mem (L := L) (b := b) hb)).2
           _ ≤ _ := H.right L

end Sarkozy.RecordInduction.Selected.Repair
