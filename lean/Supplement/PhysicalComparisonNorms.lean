module

public import Supplement.PhysicalComparisonCoefficients
public import Supplement.PhysicalMatchingPrimePrice

/-! Verify the sharp symmetric matching price at the selected middle
endpoints and isolate the two signed fold norm estimates. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
open Sarkozy.TheoremC Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PartVRecords Sarkozy.BlockSpecPaper
  Sarkozy.RecordExpansion Sarkozy.FirstStagePaper Sarkozy.MiddleComparison Sarkozy.SignedComponents
  Sarkozy.MiddleRecords Sarkozy.NormBoundsPaper3 Sarkozy.NormBoundsPaper4

set_option maxRecDepth 15000 in
private theorem matchingGates : ∀ i : Fin 33,
    GuQ (1/(pieceStart i:ℚ)) (1/(kSq i:ℚ)) ≤ comparisonSymE i ∧
    value (rows i).matchSym ≤ comparisonSymE i ∧
    0 ≤ comparisonSymE i ∧ 2 ≤ comparisonSymE i^2*(pieceStart i:ℚ) := by decide +kernel

/-- All nonfold estimates at the tighter symmetric matching price used for
the component budgets. -/
theorem comparison_nonfold {b : Blk} (i : Fin 33) (hb : pieceStart i ≤ blockLeast b)
    (hne : MiddleNonempty (primes b)) (root : FiniteLaw (ZMod 6 × Fin 2 → BlockLabel (primes b)))
    (W : MiddleWeights) (I : MiddleInputs) {r : ℝ} (hr : 0 ≤ r)
    (hrb : r = 1/Real.sqrt (blockLeast b:ℝ)) (C : FoldComponents (primes b) hne) :
    let κ := prices i
    let R := ofFoldM (primes b) (classThree_blockPrimes b) hne root W I hr (firstInputs.bmin b)
      C MainFinal2.tPaper MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
      (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE
    NonfoldSizes R.N (blockLeast b) r (comparisonSymE i) κ.aE := by
  intro κ R
  refine ⟨?_, (selected_nonfold i hb hne root W I hr hrb C).2⟩
  let h := classThree_blockPrimes (blockOf := blockMap) b
  have hX : (10:ℝ)^6 ≤ pieceStart i := by exact_mod_cast ((by decide : 10^6 ≤ PartV.Q3).trans (pieceStart_ge_Q3 i))
  have hbp (j) : (blockLeast b:ℝ) ≤ (primes b j:ℝ) := by exact_mod_cast blockLeast_le b j
  obtain ⟨hG,hs,hs0,hs2⟩ := matchingGates i
  have hp (j) : EOrthPrime (primes b j) ((comparisonSymE i:ℝ)*(1/Real.sqrt (primes b j:ℝ))) :=
    eOrthPrime_of_piece eOrthPaperInput i _ (h.mod4 j) (hb.trans (blockLeast_le b j)) (Rat.cast_le.mpr hG)
  have hprice : κ.sE ≤ (comparisonSymE i:ℝ) := Rat.cast_le.mpr hs
  intro j
  have f := match_sym_paper _ h hne root W I hr (firstInputs.bmin b) C MainFinal2.tPaper hX
    (show (pieceStart i:ℝ) ≤ (blockLeast b:ℝ) by exact_mod_cast hb) hbp
    (show 0 ≤ (comparisonSymE i:ℝ) by exact_mod_cast hs0)
    (show 2 ≤ (comparisonSymE i:ℝ)^2*(pieceStart i:ℝ) by exact_mod_cast hs2) hp j
  exact max_le (ofFold_N_le _ h hne root W I hr (firstInputs.bmin b) C MainFinal2.tPaper_nonneg
    MainFinal2.tPaper_le_one f) (mul_le_mul_of_nonneg_right hprice (one_div_nonneg.mpr (Real.sqrt_nonneg (blockLeast b:ℝ))))

/-- The only comparison estimates supplied at a physical block are
the symmetric and skew norm bounds of its two folds. -/
def FoldSizes (N : Chg → ChangeType → ℝ) (r : ℝ) (κ : MainFinal.MiddleConsts) : Prop :=
  (∀ k, N (.inl k) .sym ≤ κ.sF*r^2) ∧
  (∀ k, N (.inl k) .skew ≤ κ.ℓ*r+κ.aF*r^2)

def foldAtData (hW : Target.Weil) {b : Blk} (κ : MainFinal.MiddleConsts) :
    (S : PaperBlockSpec blockMap b) → SpecData hW firstInputs S → Prop
  | .upper _, _ => True
  | .middleUniform M, D => FoldSizes D.down.N M.r κ
  | .middleIndividual M, D => FoldSizes D.down.N M.r κ
  | .middleCoherent M, D => FoldSizes D.down.N M.r κ

def ComparisonFoldBounds (hW : Target.Weil) (A : LocalInputs) : Prop :=
  ∀ b i (hs : blockSite b = .inl i), foldAtData hW (prices i) (spec A hW b) (middleData prices b i hs)

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
