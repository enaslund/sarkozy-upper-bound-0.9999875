module

public import Supplement.PhysicalComparisonBudget
public import Supplement.PhysicalMiddlePrimeGrams
public import Sarkozy.NormBoundsPaper4.FoldBlock

/-! The symmetric and skew comparison prices of the folds from their
one-prime estimates. The multi-prime sectors fit the five chosen
comparison constants on each of the 33 pieces. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
open Sarkozy.TheoremC Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.MiddleRecords
  Sarkozy.CancellationSteps Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper
  Sarkozy.MiddleComparison Sarkozy.SignedComponents Sarkozy.SignedGram Sarkozy.SignedDecomp
  Sarkozy.NormBoundsPaper4 Sarkozy.MainFinal

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem comparisonFoldGates : ∀ i : Fin 33,
    (gamX i + eo73 i*rX i)^2 + 627/500*cpX i^2 ≤ value (rows i).foldSym ∧
    627/500*cpX i^2 ≤ value (rows i).foldRem ∧ 0 ≤ value (rows i).foldLead := by
  decide +kernel

variable (hW : Target.Weil)

/-- The one-prime centered symmetric and skew fold estimates, and centered
norm bounds for the three components that control multi-prime sectors. -/
def comparisonPrimeAt {b : Blk} (κ : MiddleConsts) : PaperBlockSpec blockMap b → Prop
  | .upper _ => True
  | .middleUniform M => FoldInputs (primes b) M.hne (foldComponents hW M.hne) κ.sF κ.aF κ.ℓ
  | .middleIndividual M => FoldInputs (primes b) M.hne (foldComponents hW M.hne) κ.sF κ.aF κ.ℓ
  | .middleCoherent M => FoldInputs (primes b) M.hne (foldComponents hW M.hne) κ.sF κ.aF κ.ℓ

def PrimeComparisonFoldBounds (A : LocalInputs) : Prop :=
  ∀ b i, blockSite b = .inl i → comparisonPrimeAt hW (prices i) (spec A hW b)

private theorem comparison_fold_sizes {b : Blk} (i : Fin 33) (hb : pieceStart i ≤ blockLeast b)
    (hne : MiddleNonempty (primes b)) (root : FiniteLaw (ZMod 6 × Fin 2 → BlockLabel (primes b)))
    (W : MiddleWeights) (I : MiddleInputs) {r : ℝ} (hr : 0 ≤ r) (hrb : r = 1/Real.sqrt (blockLeast b:ℝ))
    (hF : FoldInputs (primes b) hne (foldComponents hW hne) (prices i).sF (prices i).aF (prices i).ℓ) :
    let κ := prices i
    let R := ofFoldM (primes b) (classThree_blockPrimes b) hne root W I hr (firstInputs.bmin b)
      (foldComponents hW hne) MainFinal2.tPaper MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
      (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE
    FoldSizes R.N r κ := by
  intro κ R
  let h := classThree_blockPrimes (blockOf := blockMap) b
  have hbp (j) : (blockLeast b:ℝ) ≤ (primes b j:ℝ) := by exact_mod_cast blockLeast_le b j
  obtain ⟨hs,ha,hl⟩ := comparisonFoldGates i
  have H := fold_paper (primes b) h hne root W I hr (firstInputs.bmin b) (foldComponents hW hne)
    (reflected_components hW hne) i (b' := (blockLeast b:ℝ))
    (show (XQ i:ℝ) ≤ blockLeast b by exact_mod_cast hb) hbp
    (show 0 ≤ (prices i).ℓ from (show 0 ≤ (value (rows i).foldLead:ℝ) by exact_mod_cast hl))
    (Rat.cast_le.mpr hs) (Rat.cast_le.mpr ha) hF
  constructor
  · intro k
    conv_rhs => rw [hrb]
    exact max_le (ofFold_N_le _ h hne root W I hr (firstInputs.bmin b) (foldComponents hW hne)
      MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one (H.Fs k)) le_rfl
  · intro k
    conv_rhs => rw [hrb]
    exact max_le (ofFold_N_le _ h hne root W I hr (firstInputs.bmin b) (foldComponents hW hne)
      MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one (H.Fa k)) le_rfl

private theorem foldAt_of_prime {b : Blk} {i : Fin 33} (hb : pieceStart i ≤ blockLeast b)
    (S : PaperBlockSpec blockMap b) (sh : ShapeAt i S) (hu : ComparisonLawPaper.specUpper S = false)
    (hf : comparisonPrimeAt hW (prices i) S) :
    let κ := prices i
    foldAtData hW κ S (FoldSpec.toSpecDataM hW firstInputs MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
      (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE S (selectedMiddleFolds hW S hu)) := by
  cases S with
  | upper _ => exact False.elim sh
  | middleUniform M | middleIndividual M | middleCoherent M =>
    exact comparison_fold_sizes hW i hb M.hne _ M.W M.I M.hr (sh.2.2.trans (blockScale_eq_inv_sqrt b)) hf

theorem comparisonFolds_of_prime {A : LocalInputs} (P : PrimeComparisonFoldBounds hW A) :
    ComparisonFoldBounds hW A := by
  intro b i hs
  have hb : pieceStart i ≤ blockLeast b := by
    obtain ⟨j,hj⟩ := blockLeast_mem b
    rw [← hj]
    exact (blockPrimes_mem_piece hs j).1
  exact foldAt_of_prime hW hb (spec A hW b) (selected_shape A hW b i hs)
    (middleSite_notUpper (hW := hW) (A := A) b i hs) (P b i hs)

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
