module

public import Supplement.PublishedPhysicalBound
public import Supplement.FourCycleConstituents

/-! Recompute the scalar budgets of the actual physical comparison and matching
records from the prices of the upper blocks and the cost of all other atoms. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.Selected

open Sarkozy.PartV Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.BlockFrame
  Sarkozy.BlockAnchor Sarkozy.MainTarget Sarkozy.MainAnchor Sarkozy.BlockSpecPaper
  Sarkozy.FirstStagePaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordExpansion
  Sarkozy.TheoremCBlock Sarkozy.Functional

abbrev ScaleAtom (L : ℕ) := BlockAtom (PartVLaws.PaperAtom Blk) PaperJt L

/-- The actual prefix atom of an upper block at scale L. Its site determines the band. -/
def upperAtom (L : ℕ) : UpperPrice.UpperBlock ↪ ScaleAtom L where
  toFun b := .inl (.inr b.2.val)
  inj' := by
    rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ he
    have hxy : x = y := Sum.inr_injective (Sum.inl_injective he)
    subst y
    have hi : blockSite x = .inr i := (mem_filter.mp hx).2
    have hj : blockSite x = .inr j := (mem_filter.mp hy).2
    obtain rfl : i = j := Sum.inr_injective (hi.symm.trans hj)
    rfl

noncomputable def otherAtoms (L : ℕ) : Finset (ScaleAtom L) := (univ.map (upperAtom L))ᶜ

theorem sum_atoms_le {L : ℕ} (cost : ScaleAtom L → ℝ) (price : Blk → ℝ) (rest : ℝ)
    (hU : ∀ b : UpperPrice.UpperBlock, cost (upperAtom L b) ≤ price b.2.val)
    (hR : ∑ b ∈ otherAtoms L, cost b ≤ rest) :
    ∑ b, cost b ≤ rest + UpperPrice.upperSum price := by
  rw [← sum_add_sum_compl (univ.map (upperAtom L)) cost, add_comm, sum_map]
  apply add_le_add hR
  rw [← UpperPrice.upperSum_eq]
  exact sum_le_sum fun b _ => hU b

section Repricing

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle}
  {A : LocalInputs}
  (F : PhysicalRecords hW hMR hFour
    (spec A hW) (paperIn PaperNumbers.paperCell) (gramInputs A hW))

noncomputable def atomSelection (L : ℕ) (b : ScaleAtom L) : ℝ :=
  selectionFactor decay paperTail (paperSelAt (paperAtomMap (paperBlockOf PaperNumbers.paperCell)) decay) L b

theorem atomSelection_upper (L : ℕ) (b : UpperPrice.UpperBlock) :
    atomSelection L (upperAtom L b) = UpperPrice.selection b.2.val := rfl

/-- The comparison price uses exactly the entries in the physical bracket. -/
noncomputable def compareCost (L : ℕ) (b : ScaleAtom L) (e : ChangeType) : ℝ :=
  ∑ t, F.CL.πt L b t e * atomSelection L b

noncomputable def leftCost (L : ℕ) (b : ScaleAtom L) : ℝ :=
  ∑ t, F.ME.cL L b t * TheoremC.mass (F.ME.κL L b t) * atomSelection L b

noncomputable def rightCost (L : ℕ) (b : ScaleAtom L) : ℝ :=
  ∑ t, F.ME.cR L b t * TheoremC.mass (F.ME.κR L b t) * atomSelection L b

/-- Both matching sides use the same two assignments that dominate the physical
comparison brackets. The complementary sums include all middle and tail costs. -/
structure AtomPrices (d : LedgerInputs.Channel → ℝ) (s a : Blk → ℝ) : Prop where
  upper : ∀ L (b : UpperPrice.UpperBlock),
    compareCost F L (upperAtom L b) .sym ≤ s b.2.val ∧
    compareCost F L (upperAtom L b) .skew ≤ a b.2.val ∧
    leftCost F L (upperAtom L b) ≤ s b.2.val + a b.2.val ∧
    rightCost F L (upperAtom L b) ≤ s b.2.val + a b.2.val
  remaining : ∀ L,
    (∑ b ∈ otherAtoms L, compareCost F L b .sym) ≤ d .sym ∧
    (∑ b ∈ otherAtoms L, compareCost F L b .skew) ≤ d .skew ∧
    (∑ b ∈ otherAtoms L, leftCost F L b) ≤ d .matching ∧
    (∑ b ∈ otherAtoms L, rightCost F L b) ≤ d .matching

theorem upperSum_add (s a : Blk → ℝ) :
    UpperPrice.upperSum (fun b => s b + a b) = UpperPrice.upperSum s + UpperPrice.upperSum a := by
  simp only [UpperPrice.upperSum, sum_add_distrib]

/-- Recompute the three scalar fields, retaining the actual per-record brackets,
the left and right positive measures, and their summability witness. -/
noncomputable def withAtomPrices {d : LedgerInputs.Channel → ℝ} {s a : Blk → ℝ}
    (H : AtomPrices F d s a) :
    PhysicalRecords hW hMR hFour
      (spec A hW) (paperIn PaperNumbers.paperCell) (gramInputs A hW) := by
  let C := { F.CL with
    S := d .sym + UpperPrice.upperSum s
    A := d .skew + UpperPrice.upperSum a
    S_total := fun L => sum_atoms_le (fun b => compareCost F L b .sym) s _ (fun b => (H.upper L b).1)
      (H.remaining L).1
    A_total := fun L => sum_atoms_le (fun b => compareCost F L b .skew) a _ (fun b => (H.upper L b).2.1)
      (H.remaining L).2.1 }
  have match_le (L : ℕ) (f : ScaleAtom L → ℝ)
      (hu : ∀ b : UpperPrice.UpperBlock, f (upperAtom L b) ≤ s b.2.val + a b.2.val)
      (hc : ∑ b ∈ otherAtoms L, f b ≤ d .matching) :
      ∑ b, f b ≤ d .matching + UpperPrice.upperSum s + UpperPrice.upperSum a := by
    rw [add_assoc, ← upperSum_add]
    exact sum_atoms_le f (fun b => s b + a b) _ hu hc
  refine {CL := C, ME := ?_, SM := ?_}
  · exact { F.ME with
      T := d .matching + UpperPrice.upperSum s + UpperPrice.upperSum a
      TL_total := fun L => match_le L (leftCost F L) (fun b => (H.upper L b).2.2.1) (H.remaining L).2.2.1
      TR_total := fun L => match_le L (rightCost F L) (fun b => (H.upper L b).2.2.2) (H.remaining L).2.2.2 }
  · exact ⟨F.SM.bound, F.SM.summable⟩

end Repricing

/-- At the exact published exponent, per-atom price comparisons replace the
global matching and comparison budget hypotheses. The joint and energy input
certificates refer to the physical records with these same recomputed budgets. -/
theorem publishedBound_of_atom_prices (hW : Target.Weil) (hMR : Target.MovingRoot)
    (classes : DLK.ConstituentClassification) (A : LocalInputs)
    (F : PhysicalRecords hW hMR (DLK.fourCycle_of_constituents classes)
      (spec A hW) (paperIn PaperNumbers.paperCell) (gramInputs A hW))
    {d : LedgerInputs.Channel → ℝ} (hd : LedgerInputs.Enclosed d)
    (hBMOR : Target.BMOR) (hCells : CellEnclosures)
    {s a : Blk → ℝ} (hP : UpperPrice.LocalPrices s a) (H : AtomPrices F d s a)
    (hL : (withAtomPrices F H).toData.L₀ ≤ d .firstStage)
    (hB : (withAtomPrices F H).toData.B ≤ d .bracket) (hR : paperRIAt decay ≤ d .moment)
    (JA : JointAllocation (withAtomPrices F H).toData (LedgerInputs.ledger d).jointConstant)
    (hSF : SharpFirstTerms (withAtomPrices F H).toData)
    (hfix : (withAtomPrices F H).FixedTerms) (henv : (withAtomPrices F H).UniformTerms) :
    Target.SarkozyBound Target.epsPaper := by
  have hr := DLK.fourCycle_iff_residual.mp (DLK.fourCycle_of_constituents classes)
  apply publishedBound_of_local_prices hW hMR hr A (withAtomPrices F H) hd hL hB hR hBMOR hCells hP
    _ _ JA hSF hfix henv
  · exact le_rfl
  · change (d .sym + UpperPrice.upperSum s) + (d .skew + UpperPrice.upperSum a) ≤ _
    linarith only

end Sarkozy.RecordInduction.Selected
