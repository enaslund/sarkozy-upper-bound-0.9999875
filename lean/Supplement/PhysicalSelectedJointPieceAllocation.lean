module

public import Supplement.PhysicalSelectedJointFoldEndpoint
public import Supplement.PhysicalSelectedJointUniformPieces

/-! The joint allocation with the Section 22 piece-start prices for the
first 26 physical singleton folds and the positive root-carry lower bound. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.OpsVariance
  Sarkozy.Variance Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport
  Sarkozy.FirstStagePaper Sarkozy.MiddleRecords Sarkozy.SignedComponents ChosenMiddle
open scoped Topology

namespace ChosenMiddle

noncomputable def pieceFoldCap (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) (j : Fin 2) : ℝ :=
  if i.val<26 then uniformPieceMaximum i else rootFoldMaximum (primes b) hn (root i) j

noncomputable def pieceFoldRatio (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b))
    (C : FoldComponents (primes b) hn) : ℝ := ∑ j : Fin 2,foldMeanWeight b i hn C j/pieceFoldCap b i hn j

private theorem pieceFoldRatio_le {b : Blk} {i : Fin 33} (hs : blockSite b=.inl i) (hn : MiddleNonempty (primes b))
    (C : FoldComponents (primes b) hn) (w : Target.Weil) (ao : Target.AhlgrenOno) :
    pieceFoldRatio b i hn C ≤ foldMeanRatio b i hn C := by
  apply sum_le_sum; intro j _
  have h : rootFoldMaximum (primes b) hn (root i) j ≤ pieceFoldCap b i hn j := by
    unfold pieceFoldCap
    split_ifs with hi
    · exact (physical_uniform_piece hs hi hn w ao j).1
    · rfl
  exact div_le_div_of_nonneg_left (foldMeanWeight_nonneg ..) (zero_lt_one.trans_le (one_le_rootFoldMaximum ..)) h

end ChosenMiddle

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A)
local notation "Native" => signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)
variable {d : LedgerInputs.Channel → ℝ} (H : ComplementBounds (prefixOnly (refinementOfMiddle
  (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
  (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

private theorem restored_covers_matching (L : ℕ) (B : Finset ℤ) (b : Blk) (i : Fin 33)
    (hn : MiddleNonempty (primes b)) (C : FoldComponents (primes b) hn) :
    let Y := oneBlockEnergy H L B (.inl (.inr b))
    Y (matchingMean b i hn C) ≤ Y (restoredOneBlock b i hn C) := by
  intro Y
  have hr : restoredOneBlock b i hn C = (∑ j : Fin 2,foldMeanWeight b i hn C j • oldFold b i hn j)+matchingMean b i hn C := rfl
  rw [hr,map_add,map_sum,le_add_iff_nonneg_left]
  apply sum_nonneg; intro j _
  rw [map_smul,smul_eq_mul]
  apply mul_nonneg (foldMeanWeight_nonneg ..)
  apply oneBlockEnergy_nonneg H L B _ (isFamilyCut_fold j)
  have he : oldFold b i hn j=(firstChamberCut (foldCutA j)).diagonalLaw (foldHalfLaw (primes b) hn j).weight :=
    (eq_diagonalLaw_of_isDiagonalAt _ (isDiagonalAt_fold _ j)).trans (congrArg _ (oldFold_half i hn j))
  rw [he]
  exact ReflectionCut.diagonalLaw_positive _ (foldHalfLaw (primes b) hn j).nonneg

noncomputable def pieceFoldPrice (L : ℕ) (B : Finset ℤ) (b : Blk) (i : Fin 33) : ℝ :=
  max 0 (rootCarryMain U H L B b i) * pieceFoldRatio b i (blockNonempty hW b) (physicalFolds hW b)

/-- Both physical singleton fold integrals have been estimated, with an
explicit density cap on all 26 uniform-root pieces. Matching integrals,
higher supports and the remaining allocation terms keep their original values. -/
theorem recoveredSingletonBound_of_pieceFold (ao : Target.AhlgrenOno) {h : ℝ}
    (hb : FoldAllocationBound U g H (foldMeanCreditWith U g H (pieceFoldPrice U g H)) h) :
    RecoveredSingletonBound U g H h := by
  apply recoveredSingletonBound_of_meanCredit U g H hb (∑ b,foldMeanError hW b)
  · apply sum_nonneg; intro b _
    cases hs : blockSite b with
    | inl i => rw [foldMeanError,hs]; exact mul_nonneg (foldMeanRatio_nonneg ..) (physical_nonroot_mass_pos ..).le
    | inr k => simp [foldMeanError,hs]
  apply foldMeanCredit_le_of_price U g H
  obtain ⟨c,hc,ht⟩ := physical_fold_mean_singleton U H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY b i hs hn F Y
  by_cases hr : 0 ≤ rootCarryMain U H L B b i
  · have h := pieceFoldRatio_le hs hn F hW ao
    have hmain := mul_le_mul_of_nonneg_left h hr
    rw [pieceFoldPrice,max_eq_right hr]
    exact (add_le_add_left hmain _).trans (hL C hC hi B hB hY b i hs)
  · rw [pieceFoldPrice,max_eq_left (le_of_not_ge hr),zero_mul,zero_add]
    apply (restored_covers_matching U g H L B b i hn F).trans
    apply le_add_of_nonneg_right
    exact mul_nonneg (mul_nonneg (foldMeanRatio_nonneg ..) (physical_nonroot_mass_pos ..).le)
      (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _))

variable (K : ComplementBounds (prefixOnly (blockRefinement (refinementOfMiddle
  (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
  (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g))))) d)

def PieceFoldBlockBound (h : ℝ) : Prop :=
  let P := transferSingletonBounds U g (blockRefinement_middle Native) K
  FoldAllocationBound U g P (foldMeanCreditWith U g P (pieceFoldPrice U g P)) h

theorem recoveredBlockSingletonBound_of_pieceFold (ao : Target.AhlgrenOno) {h : ℝ} (hb : PieceFoldBlockBound U g K h) :
    RecoveredBlockSingletonBound U g K h := recoveredSingletonBound_of_pieceFold U g _ ao hb

end Sarkozy.RecordInduction.Selected.Repair
