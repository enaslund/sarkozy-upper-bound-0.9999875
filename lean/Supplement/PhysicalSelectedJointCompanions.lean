module

public import Supplement.PhysicalSelectedSignedGrams
public import Supplement.PhysicalProductionMiddleDiagonals

/-! The fold companion resources in the joint allocation of §24a, on the
actual reserved-diagonal emissions of each selected middle block. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.SignedGram Sarkozy.SignedDecomp Sarkozy.SignedComponents
  Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper
  Sarkozy.PaperNumbers Sarkozy.ClassData Sarkozy.RecordInduction.Production Sarkozy.MiddleComparison
  Sarkozy.CancellationSteps Sarkozy.MiddleRecords Sarkozy.MiddleRecords.CompletionData Sarkozy.MainAnchor Sarkozy.PartVRecords Sarkozy.TheoremC

set_option maxHeartbeats 0 in
theorem jointDensityRows : ∀ i : Fin 33, hX i ≤ hStar := by decide +kernel

theorem jointDensityPiece {b : Blk} {i : Fin 33} (hs : blockSite b = .inl i) (hne : MiddleNonempty (primes b)) :
    DensityLe (lawF (primes b) hne).weight (blockGraphLaw (primes b) (foldGraph (Fin 1)) hne.F1).weight
      (hX i:ℝ) := by
  let pr := primes b
  have hXp (j) : XQ i ≤ pr j := (blockPrimes_mem_piece hs j).1
  have h3 (j) : pr j%4=3 := (blockPrimes_mod_ge b j).1
  have h19 (j) : 19 ≤ pr j := (by decide : 19 ≤ 2^24).trans (SignedEstimates.blockPrime_ge b j)
  obtain ⟨h24,_,_,hE⟩ := table_check i
  have h5 : 5 ≤ XQ i := (by decide : 5 ≤ 2^24).trans h24
  have hbud : ∑ j, Real.log (pr j:ℝ) ≤ 570 := BlockAdapter.middleBudget_real ▸ (paperCell_budget b).1 i hs
  have hcard := card_le_of_budget (le_trans (by norm_num) h24) hXp hbud hE
  have hh : Hblock pr ≤ (hX i:ℝ) := by
    rw [hX_cast h5]
    exact Hblock_le (by exact_mod_cast h5) (fun j => by exact_mod_cast hXp j) hcard
  intro f
  refine (densityLe_block pr hne h3 h19 f).trans ?_
  exact mul_le_mul_of_nonneg_right hh
    (dform_nonneg (blockGraphLaw pr (foldGraph (Fin 1)) hne.F1).nonneg f)

theorem jointDensity {b : Blk} {i : Fin 33} (hs : blockSite b = .inl i) (hne : MiddleNonempty (primes b)) :
    DensityLe (lawF (primes b) hne).weight (blockGraphLaw (primes b) (foldGraph (Fin 1)) hne.F1).weight
      (hStar:ℝ) := by
  intro f
  exact (jointDensityPiece hs hne f).trans (mul_le_mul_of_nonneg_right
    ((Rat.cast_le (K := ℝ)).mpr (jointDensityRows i))
    (dform_nonneg (blockGraphLaw (primes b) (foldGraph (Fin 1)) hne.F1).nonneg f))

/-- Domination holds after placement of either fold on all 72 slots, including
for arbitrary nonnegative functions of the resulting diagonal. -/
theorem jointCompanionPiece {b : Blk} {i : Fin 33} (hs : blockSite b = .inl i) (hne : MiddleNonempty (primes b))
    (root : FiniteLaw (ZMod 6 × Fin 2 → BlockLabel (primes b))) (j : Fin 2)
    (f : (Slot → BlockLabel (primes b)) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    let F := middleBlockFieldLaws (primes b) hne root
    (middleDiagonal F (true,⟨.D,foldPat j⟩)).expect f ≤
      (hX i:ℝ)*(middleDiagonal F (false,⟨.D,foldPat j⟩)).expect f := by
  intro F
  let u (x : Fin 3 → BlockLabel (primes b)) := f (fun v => x (PType.pat .D (foldPat j) v.1))
  have hu x : 0 ≤ u x := hf _
  have hh := jointDensityPiece hs hne (fun x => √(u x))
  unfold mform dform at hh
  simp only [←sq,Real.sq_sqrt (hu _)] at hh
  change (emit _ _).expect f ≤ _*(emit _ _).expect f
  rw [expect_emit,expect_emit]
  exact hh

theorem jointCompanion {b : Blk} {i : Fin 33} (hs : blockSite b = .inl i) (hne : MiddleNonempty (primes b))
    (root : FiniteLaw (ZMod 6 × Fin 2 → BlockLabel (primes b))) (j : Fin 2)
    (f : (Slot → BlockLabel (primes b)) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    let F := middleBlockFieldLaws (primes b) hne root
    (middleDiagonal F (true,⟨.D,foldPat j⟩)).expect f ≤
      (hStar:ℝ)*(middleDiagonal F (false,⟨.D,foldPat j⟩)).expect f := by
  intro F
  exact (jointCompanionPiece hs hne root j f hf).trans (mul_le_mul_of_nonneg_right
    ((Rat.cast_le (K := ℝ)).mpr (jointDensityRows i)) (sum_nonneg fun x _ =>
      mul_nonneg ((middleDiagonal F (false,⟨.D,foldPat j⟩)).nonneg x) (hf x)))

/-- On either side the actual companion coefficient funds the paper’s
σ-allocation to the corresponding actual fold diagonal. -/
theorem jointFoldReserve {b : Blk} {i : Fin 33} (hs : blockSite b = .inl i) (hne : MiddleNonempty (primes b))
    (root : FiniteLaw (ZMod 6 × Fin 2 → BlockLabel (primes b))) (j : Fin 2)
    (f : (Slot → BlockLabel (primes b)) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    let F := middleBlockFieldLaws (primes b) hne root
    (sigmaQ:ℝ)*(pieceWeights i).w .D*(middleDiagonal F (true,⟨.D,foldPat j⟩)).expect f ≤
      ((pieceWeights i).w .D*side i-(pieceWeights i).v .D)*
        (middleDiagonal F (false,⟨.D,foldPat j⟩)).expect f := by
  intro F
  have hh := jointCompanion hs hne root j f hf
  have hs0 : (0:ℝ) ≤ (sigmaQ:ℝ)*(pieceWeights i).w .D :=
    mul_nonneg (by norm_num [sigmaQ]) ((pieceWeights i).w_nonneg .D)
  refine (mul_le_mul_of_nonneg_left hh hs0).trans ?_
  rw [←mul_assoc]
  have hc := fold_side_reserve i
  rw [mul_right_comm (sigmaQ:ℝ)] at hc
  exact mul_le_mul_of_nonneg_right hc (sum_nonneg fun x _ => mul_nonneg
    ((middleDiagonal F (false,⟨.D,foldPat j⟩)).nonneg x) (hf x))

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
