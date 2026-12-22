module

public import Supplement.PhysicalSelectedJointTiltedVariance
public import Supplement.PhysicalSelectedJointRestoredFold

/-! Rational chi-square endpoints for the seven selected tilted roots. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.PartV Sarkozy.TheoremC Sarkozy.SignedDecomp Sarkozy.BlockAdapter Sarkozy.BlockSpecPaper
  Sarkozy.MainAnchor Sarkozy.PaperNumbers Sarkozy.FirstStagePaper Sarkozy.Variance Sarkozy.SignedComponents

/-- The tilted-chamber field of the selected middle root estimates. -/
abbrev TiltedPrimeRows := ∀ (i : Fin 33) (p : ℕ) [Fact p.Prime],26 ≤ i.val → p%4=3 →
  pieceStart i ≤ p → p < pieceStop i → MiddleRoot.AtPrime i .chamber p

/-- The rational block bound from the two-sided chamber form and the piece's
upper bound on its number of primes. -/
def tiltedPieceChi (i : Fin 33) : ℚ :=
  let a := MiddleRoot.params i .chamber
  (1+(1+a.g*rX i)*(a.B/(XQ i)))^(nX i)-1

/-- The rounded block chi-square, in units of `10⁻¹³`, for pieces 26 to 32. -/
def tiltedChiUnits (i : Fin 33) : ℕ :=
  [6402330,3344868,1769513,514611,118728,6734,5031].getD (i.val-26) 0

private theorem tilted_table : ∀ i : Fin 33,26 ≤ i.val → tiltedPieceChi i ≤ (tiltedChiUnits i:ℚ)/10^13 := by
  decide +kernel

/-- Chi-square of each of the actual old fold marginals of the six
individual-square roots and the final 39-support coherent root. -/
theorem physical_tilted_piece {b : Blk} {i : Fin 33} (hs : blockSite b=.inl i) (hi : 26 ≤ i.val)
    (hn : MiddleNonempty (primes b)) (roots : TiltedPrimeRows) (j : Fin 2) :
    chiSq (rootHalfLaw (primes b) hn (root i) j).weight (foldHalfLaw (primes b) hn j).weight ≤ (tiltedPieceChi i:ℝ) := by
  let pr := primes b
  obtain ⟨hg,hB,_⟩ := MiddleRoot.inflation i .chamber
  have hpX (k) : XQ i≤pr k := (blockPrimes_mem_piece hs k).1
  obtain ⟨h24,_,_,ht⟩ := table_check i
  have hX : (0:ℝ)<XQ i := by exact_mod_cast (show 0<2^24 by decide).trans_le h24
  have hp (k) : (0:ℝ)<pr k := hX.trans_le (by exact_mod_cast hpX k)
  have hbp (k) : (blockLeast b:ℝ) ≤ pr k := by exact_mod_cast blockLeast_le b k
  have hXb : (XQ i:ℝ)≤blockLeast b := by
    obtain ⟨k,hk⟩ := blockLeast_mem b; rw [←hk]; exact_mod_cast hpX k
  obtain ⟨hsr,hrx⟩ := scale_bounds i (blockScale_pos b).le (blockScale_sq_mul b) hbp hXb
  have hrx0 : 0≤(rX i:ℝ) := by unfold rX; push_cast; positivity
  have hbud : ∑ k,Real.log (pr k:ℝ)≤570 := middleBudget_real ▸ (paperCell_budget b).1 i hs
  have hcard := card_le_of_budget (show 2≤XQ i from (by decide : 2≤2^24).trans h24) hpX hbud ht
  have hc (k) := roots i (pr k) hi (blockPrimes_mod_ge b k).1 (hpX k) (blockPrimes_mem_piece hs k).2
  apply (physical_tilted_block_chiSq pr hn (root i) j hg hB hc).trans
  rw [tiltedPieceChi]; push_cast
  apply chiSq_prod_le_pow _ _ _ hcard
  · intro k; exact mul_nonneg (add_nonneg zero_le_one (mul_nonneg hg (inv_nonneg.mpr (Real.sqrt_nonneg _)))) (div_nonneg hB (hp k).le)
  · intro k
    exact mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((hsr k).trans hrx) hg))
      (div_le_div_of_nonneg_left hB hX (by exact_mod_cast hpX k)) (div_nonneg hB (hp k).le)
      (add_nonneg zero_le_one (mul_nonneg hg hrx0))
  · exact mul_nonneg (add_nonneg zero_le_one (mul_nonneg hg hrx0)) (div_nonneg hB hX.le)

/-- The coefficient used in the existing restored fold price has the
same explicit seven numerical upper bounds, uniformly in the block and half. -/
theorem pieceFoldChi_le_tilted_table {b : Blk} {i : Fin 33} (hs : blockSite b=.inl i) (hi : 26 ≤ i.val)
    (hn : MiddleNonempty (primes b)) (roots : TiltedPrimeRows) (j : Fin 2) :
    pieceFoldChi b i hn j ≤ (tiltedChiUnits i:ℝ)/10^13 := by
  rw [pieceFoldChi,ite_eq_right (by omega)]
  have ht := (Rat.cast_le (K:=ℝ)).mpr (tilted_table i hi)
  push_cast at ht
  exact (physical_tilted_piece hs hi hn roots j).trans ht

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
