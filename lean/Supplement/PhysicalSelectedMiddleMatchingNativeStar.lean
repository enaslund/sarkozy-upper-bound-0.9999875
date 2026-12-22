module

public import Supplement.PhysicalSelectedMiddleMatchingBlockStar
public import Supplement.PhysicalSelectedMiddleMatchingPairLaw
public import Supplement.PhysicalMatchingNorms
public import Sarkozy.MiddleRecords.MatchingCoefficients

/-! Transfer the actual matching skew and its Paley singleton form to each
original emitted reserved-cut orientation, at the published piece price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Matrix Sarkozy.TheoremC Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.PartV Sarkozy.PartVLaws
  Sarkozy.PartVRecords Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.SignedComponents Sarkozy.MiddleComparison
  Sarkozy.MainFinal Sarkozy.NormBoundsPaper3 Sarkozy.NormBoundsPaper2 Sarkozy.RecordExpansion Sarkozy.MiddleRecords ChosenMiddle

set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

noncomputable def radius (b : Blk) : ℝ := 1/Real.sqrt (blockLeast b:ℝ)

noncomputable def nativeLead (b : Blk) (s : Fin 2) (F G : MatchingPair.Half b→ℝ) : ℝ :=
  blockLead (primes b) (lift3 (me (primes b) s F)) (lift3 (me (primes b) s G))

noncomputable def nativeNorm (w : Target.Weil) (b : Blk) (s : Fin 2) (F G : MatchingPair.Half b→ℝ) : ℝ :=
  Real.sqrt (MatchingPair.halfE w b s (fun x=>F x^2))*Real.sqrt (MatchingPair.halfE w b s (fun x=>G x^2))

private theorem native_square (w : Target.Weil) (b : Blk) (s : Fin 2) (F : MatchingPair.Half b→ℝ) :
    MatchingPair.halfE w b s (fun x=>F x^2)=ip (fun j=>m3 (primes b j)) (lift3 (me (primes b) s F)) (lift3 (me (primes b) s F)) := by
  have hb := hsq_oldE (primes b) (blockNonempty w b) s F
  apply Eq.trans _ hb
  simp only [MatchingPair.halfE,MatchingPair.halfWeight,hsq,pow_two]
  rfl

theorem actual_prime_floor (b : Blk) : (256:ℝ) ≤ blockLeast b := by
  have h : (2:ℝ)^24 ≤ (blockLeast b:ℝ) := by exact_mod_cast two_pow_24_le_blockLeast b
  exact (by norm_num : (256:ℝ) ≤ 2^24).trans h

theorem radius_pos (b : Blk) : 0<radius b := one_div_pos.mpr (Real.sqrt_pos.mpr ((by norm_num : (0:ℝ)<256).trans_le (actual_prime_floor b)))

theorem piece_price_ge (i : Fin 33) : 10 ≤ rEX (1/(pieceStart i:ℝ)) (1/(Nat.sqrt (pieceStart i):ℝ)) := by
  have h0 : (100:ℝ) ≤ (pieceStart i:ℝ) := by exact_mod_cast (le_trans (by decide : 100 ≤ PartV.Q3) (pieceStart_ge_Q3 i))
  have h := rEX_ge (q:=1/(pieceStart i:ℝ)) (r:=1/(Nat.sqrt (pieceStart i):ℝ)) (by positivity) (one_div_le_one_div_of_le (by norm_num) h0) (by positivity)
  nlinarith only [h,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]

/-- Part N3, on both native physical matching orientations. The leading term
is literally the orthogonal singleton sum of the two crossed edge kernels. -/
theorem physical_native_star (w : Target.Weil) (b : Blk) (hne : MiddleNonempty (primes b))
    (root : FiniteLaw (ZMod 6×Fin 2→BlockLabel (primes b))) (W : MiddleWeights) (I : MiddleInputs)
    {r : ℝ} (hr : 0 ≤ r) (C : FoldComponents (primes b) hne) (t : ℝ) (s : Fin 2) (F G : MatchingPair.Half b→ℝ) :
    let D := foldChange (primes b) (classThree_blockPrimes b) hne root W I hr (firstInputs.bmin b) C t (.inr (.inl s)) .skew
    |reservedCut.form D F G-nativeLead b s F G| ≤ 10*radius b^3*nativeNorm w b s F G ∧
      |nativeLead b s F G| ≤ radius b/(1-1/(blockLeast b:ℝ))*nativeNorm w b s F G := by
  let u := lift3 (me (primes b) s F)
  let v := lift3 (me (primes b) s G)
  have h := block_star (primes b) (blockE_nonempty (primes b) (classThree_blockPrimes b))
    (fun j=>(blockPrimes_mod_ge b j).1) (actual_prime_floor b) (fun j=>by exact_mod_cast blockLeast_le b j) u v
  dsimp only
  rw [form_match_skew]
  simp only [nativeLead,nativeNorm,native_square,radius]
  exact h

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
