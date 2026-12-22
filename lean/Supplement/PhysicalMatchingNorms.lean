module

public import Supplement.PhysicalMiddlePrices
public import Sarkozy.NormBoundsPaper2.Constructor
public import Sarkozy.NormBoundsPaper3.Final
public import Sarkozy.NormBoundsPaper4.EEps

/-! The nonfold prices of the actual selected signed comparison. The
symmetric matching uses the proved one-prime bound of §21. The skew
matching and the merge and constant prices use the chosen endpoints. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PartVRecords
  Sarkozy.RecordExpansion Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper
  Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.MiddleComparison Sarkozy.MiddleRecords
  Sarkozy.SignedComponents Sarkozy.NormBoundsPaper Sarkozy.NormBoundsPaper2 Sarkozy.NormBoundsPaper3
  Sarkozy.NormBoundsPaper4

set_option maxRecDepth 10000 in
private theorem chosenMatchingGates : ∀ i : Fin 33,
    let X := (pieceStart i : ℚ)
    value (rows i).matchSym ≤ HsumProof.kSE i ∧
      X*(X+2)/(X^2-3*X+4) ≤ value (rows i).matchSkew := by decide +kernel

/-- The five norm estimates used after removing the folds from the
comparison price. -/
def NonfoldSizes (N : Chg → ChangeType → ℝ) (b r sE aE : ℝ) : Prop :=
  (∀ i, N (.inr (.inl i)) .sym ≤ sE*(1/Real.sqrt b)) ∧
  (∀ i, N (.inr (.inl i)) .skew ≤ aE*(1/Real.sqrt b)) ∧
  MergeRepairBounds b (fun j => N (.inr (.inr (.inl j))) .sym)
    (fun j => N (.inr (.inr (.inl j))) .skew) ∧
  (∀ k, N (.inr (.inr (.inr k))) .sym ≤ r^2/(1-1/b)^2) ∧
  (∀ k, N (.inr (.inr (.inr k))) .skew ≤ r/(1-1/b))

/-- At each actual block, the maximum of the optimal norm and the
chosen price is bounded with a certified single-prime symmetric price.
This result applies to all three choices of the middle root law. -/
theorem selected_nonfold {b : Blk} (i : Fin 33) (hb : pieceStart i ≤ blockLeast b)
    (hne : MiddleNonempty (primes b)) (root : FiniteLaw (ZMod 6 × Fin 2 → BlockLabel (primes b)))
    (W : MiddleWeights) (I : MiddleInputs) {r : ℝ} (hr : 0 ≤ r)
    (hrb : r = 1/Real.sqrt (blockLeast b:ℝ)) (C : FoldComponents (primes b) hne) :
    let κ := prices i
    let R := ofFoldM (primes b) (classThree_blockPrimes b) hne root W I hr (firstInputs.bmin b)
      C MainFinal2.tPaper MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
      (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE
    NonfoldSizes R.N (blockLeast b) r (HsumProof.kSE i) κ.aE := by
  intro κ R
  let h := classThree_blockPrimes (blockOf := blockMap) b
  let bl := (blockLeast b:ℝ)
  have h24 : (2:ℝ)^24 ≤ bl := by
    change (2:ℝ)^24 ≤ (blockLeast b:ℝ)
    exact_mod_cast two_pow_24_le_blockLeast b
  have hbp (j) : bl ≤ (primes b j:ℝ) := by
    change (blockLeast b:ℝ) ≤ (primes b j:ℝ)
    exact_mod_cast blockLeast_le b j
  have hX : (10:ℝ)^6 ≤ pieceStart i := by
    exact_mod_cast (le_trans (by decide : 10^6 ≤ PartV.Q3) (pieceStart_ge_Q3 i))
  have hXb : (pieceStart i:ℝ) ≤ bl := by
    change (pieceStart i:ℝ) ≤ (blockLeast b:ℝ)
    exact_mod_cast hb
  have he0 : 0 ≤ (HsumProof.kSE i:ℝ) := (sE_facts i).1
  have he2 : 2 ≤ (HsumProof.kSE i:ℝ)^2*(pieceStart i:ℝ) := (sE_facts i).2
  have hE (j) : EOrthPrime (primes b j) ((HsumProof.kSE i:ℝ)*(1/Real.sqrt (primes b j:ℝ))) :=
    esPrimeInput_of_paper eOrthPaperInput i _ (h.mod4 j) (hb.trans (blockLeast_le b j))
  have hA : fX (pieceStart i:ℝ) ≤ κ.aE := by
    change (pieceStart i:ℝ)*(_+2)/(_^2-3*_+4) ≤ (value (rows i).matchSkew:ℝ)
    exact_mod_cast (chosenMatchingGates i).2
  have hS : κ.sE ≤ (HsumProof.kSE i:ℝ) := by
    change (value (rows i).matchSym:ℝ) ≤ (HsumProof.kSE i:ℝ)
    exact_mod_cast (chosenMatchingGates i).1
  have hn {t : Chg} {e : ChangeType} {K : ℝ}
      (hk : FormBound reservedCut (mOf (middleFrame (primes b) hne root W I hr bl h) t)
        (foldChange (primes b) h hne root W I hr bl C MainFinal2.tPaper t e) K)
      (hpay : boundN r bl κ.sF κ.aF κ.ℓ κ.sE κ.aE t e ≤ K) : R.N t e ≤ K :=
    max_le (ofFold_N_le _ h hne root W I hr bl C MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one hk) hpay
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact hn (match_sym_paper _ h hne root W I hr bl C _ hX hXb hbp he0 he2 hE j)
      (mul_le_mul_of_nonneg_right hS (by positivity))
  · intro j
    exact hn (match_skew_paper _ h hne root W I hr bl C _ (by linarith) hXb (by linarith) hbp hA j) le_rfl
  · refine ⟨fun _ => R.N_nonneg _ _, fun _ => R.N_nonneg _ _, ?_, ?_, ?_, ?_⟩
    · intro s k hk
      exact hn (mirror_sym_paper _ h hne root W I hr bl C _ h24 hbp s k hk) (by simp only [boundN, hk, ite_false, bl, le_rfl])
    · intro s k hk
      exact hn (mirror_skew_paper _ h hne root W I hr bl C _ h24 hbp s k hk) (by simp only [boundN, hk, ite_false, bl, le_rfl])
    · intro s
      exact hn (merge2_sym_paper _ h hne root W I hr bl C _ (by linarith) hbp s) (by simp only [boundN, ite_true, bl, le_rfl])
    · intro s
      exact hn (merge2_skew_paper _ h hne root W I hr bl C _ (by linarith) hbp s) (by simp only [boundN, ite_true, bl, le_rfl])
  · intro k
    exact hn (const_sym_paper _ h hne root W I hr bl C _ (by linarith) hbp hrb k) le_rfl
  · intro k
    exact hn (const_skew_paper _ h hne root W I hr bl C _ (by linarith) hbp hrb k) le_rfl

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
