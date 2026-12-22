module

public import Supplement.RepairSummabilityTail

/-! Weighted summability for the paper's prefix matching refinements and
physical one-way tail. No matching refinement is used on a tail prime. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.Selected.Repair

open Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.CancellationSteps Sarkozy.BlockSpecPaper
  Sarkozy.FirstStagePaper Sarkozy.GramBracketPaper Sarkozy.BlockAnchor Sarkozy.MainTarget Sarkozy.MainAnchor
  Sarkozy.TheoremC Sarkozy.TheoremCBlock Sarkozy.BlockFrame Sarkozy.RecordExpansion Sarkozy.EnvelopesPaper
  Sarkozy.RecordInduction.BlockClosing

/-- A finite prefix has bounded weights even when its record prices vary with the scale. -/
private theorem weighted_of_total {X Y : Type*} [Fintype X] [Fintype Y]
    (w g : X ⊕ Y → ℝ) (W P B : ℝ) (hW : 0 ≤ W) (hw : ∀ x, w (.inl x) ≤ W)
    (hg : ∀ b, 0 ≤ g b) (ht : ∑ b, g b ≤ P)
    (hy : ∑ y, w (.inr y) * g (.inr y) ≤ B) : ∑ b, w b * g b ≤ W*P+B := by
  rw [Fintype.sum_sum_type] at ht ⊢
  apply add_le_add _ hy
  calc ∑ x, w (.inl x) * g (.inl x) ≤ ∑ x, W * g (.inl x) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hw x) (hg _)
    _ = W * ∑ x, g (.inl x) := (mul_sum ..).symm
    _ ≤ W*P := mul_le_mul_of_nonneg_left (by
      have ht0 : 0 ≤ ∑ y, g (.inr y) := sum_nonneg fun _ _ => hg _
      linarith) hW

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A}

noncomputable def prefixOnly (G : Refinement I.toFamily) : Refinement I.toFamily :=
  G.restrictAtoms (fun _ b => b.isLeft)

private noncomputable abbrev chosen (G : Refinement I.toFamily) := onOthers (prefixOnly G)

attribute [local irreducible] otherAtoms kept

private theorem K_tail (G : Refinement I.toFamily) (L : ℕ) (j : PaperJt L) :
    (chosen G).KpriceL L (.inr j) + (chosen G).KpriceR L (.inr j) = 0 := by
  unfold EnvelopeRefinement.KpriceL EnvelopeRefinement.KpriceR chosen onOthers prefixOnly
  simp only [EnvelopeRefinement.restrictAtoms, Sum.isLeft_inr, Bool.false_eq_true,
    ↓reduceIte, ite_self, zero_mul, sum_const_zero, add_zero]

private theorem pi_nonneg (L : ℕ) (b : ScaleAtom L) (t : I.toFamily.comparison.T L b) (e : ChangeType) :
    0 ≤ I.toFamily.comparison.π L b t e :=
  mul_nonneg (I.toFamily.comparison.πt_nonneg ..) (selection_nonneg L b)

private theorem other_nonneg (G : Refinement I.toFamily) (L : ℕ) (b : ScaleAtom L) :
    0 ≤ G.otherPrice L b := by
  apply sum_nonneg
  intro t _
  split_ifs
  · exact le_rfl
  · exact add_nonneg (pi_nonneg L b t _) (pi_nonneg L b t _)

private theorem K_nonneg (G : Refinement I.toFamily) (L : ℕ) (b : ScaleAtom L) :
    0 ≤ G.KpriceL L b + G.KpriceR L b :=
  add_nonneg (sum_nonneg fun i _ => mul_nonneg (mul_nonneg (G.kL_nonneg ..)
    (mass_nonneg_of (G.κK_pos L b i).1)) (selection_nonneg L b))
    (sum_nonneg fun i _ => mul_nonneg (mul_nonneg (G.kR_nonneg ..)
      (mass_nonneg_of (G.κK_pos L b i).1)) (selection_nonneg L b))

private theorem K_le_prices (G : Refinement I.toFamily) (L : ℕ) (b : ScaleAtom L) :
    G.KpriceL L b + G.KpriceR L b ≤ G.priceL L b + G.priceR L b :=
  add_le_add (le_add_of_nonneg_right (other_nonneg G L b)) (le_add_of_nonneg_right (other_nonneg G L b))

noncomputable abbrev prefixW := prefixWeight (paperAtomMap blockMap) paperTail paperPP paperEP

/-- CP8 follows from the finite prefix bounds, the explicit tail decay,
and the use of the original norm envelopes at all tail atoms. -/
noncomputable def summability {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
    (H : ComplementBounds (prefixOnly G) d) :
    SummabilityInputs paperPP paperEP (onOthers (prefixOnly G)) where
  σCL := prefixW * (I.toFamily.comparison.S + I.toFamily.comparison.A) +
    (MainFinalF1c.kSTC + MainFinalF1c.kATC) / 2^124
  hCL L := by
    apply weighted_of_total _ _ _ _ _ prefixWeight_nonneg (fun x => weight_inl_le L x)
    · intro b
      exact add_nonneg (sum_nonneg (fun t _ => pi_nonneg L b t _))
        (sum_nonneg (fun t _ => pi_nonneg L b t _))
    · rw [sum_add_distrib]
      exact add_le_add (I.toFamily.comparison.S_total L) (I.toFamily.comparison.A_total L)
    · exact I.weighted_tail L
  σK := prefixW * (matchBudget I.toFamily d + matchBudget I.toFamily d)
  hK L := by
    rw [← add_zero (prefixW * _)]
    apply weighted_of_total _ _ _ _ _ prefixWeight_nonneg (fun x => weight_inl_le L x)
      (K_nonneg (chosen G) L)
    · apply (sum_le_sum fun b _ => K_le_prices (chosen G) L b).trans
      rw [sum_add_distrib]
      exact add_le_add (matching_total H L).1 (matching_total H L).2
    · simp only [K_tail G L, mul_zero, sum_const_zero, le_refl]

end Sarkozy.RecordInduction.Selected.Repair
