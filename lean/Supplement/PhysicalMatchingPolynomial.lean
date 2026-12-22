module

public import Supplement.PhysicalMatchingCharges

/-! Reduce the nonfold price polynomial for a block to its quadratic and
cubic charges with the published piece's inverse square-root bound. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
open Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.MiddleRecords Sarkozy.MainFinal
open CompletionData

private def fourth (i : Fin 33) : ℚ :=
  let W := record i
  let q := 1/(pieceStart i:ℚ)
  2*W.vC + W.wR*(20/((1-2*q)*(1-3*q)) + 4/(1-2*q) + 2/(1-q)) + 2*W.wC/(1-q)
private def fifth (i : Fin 33) : ℚ := 2*(record i).wC/(1-1/(pieceStart i:ℚ))^2

set_option maxRecDepth 12000 in
private theorem higher_nonneg : ∀ i : Fin 33, 0 ≤ fourth i ∧ 0 ≤ fifth i := by decide +kernel

theorem nonfold_polynomial (b : Blk) (i : Fin 33) (hb : (pieceStart i : ℝ) ≤ blockLeast b) :
    MainFinal.midPoly (pieceWeights i) (pieceInputs i) (MiddleRefinement.noFoldConsts (matchingPrices i))
      (pieceStart i) (blockLeast b) ≤ (matchTwo i:ℝ)*BlockSpecPaper.blockScale b^2 +
        (matchThree i:ℝ)*BlockSpecPaper.blockScale b^3 := by
  let r := BlockSpecPaper.blockScale b
  let u := (radius i:ℝ)
  have hr : 0 ≤ r := (blockScale_pos b).le
  have hru : r ≤ u := by
    rw [show r = 1/Real.sqrt (blockLeast b:ℝ) from blockScale_eq_inv_sqrt b]
    have hu := invSqrt_le_rX (X := pieceStart i) (by
      exact le_trans (by decide : 1 ≤ PartV.Q3) (pieceStart_ge_Q3 i)) hb
    change _ ≤ ((1 / ((pieceStart i).sqrt:ℚ):ℚ):ℝ)
    simpa only [rXof, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using hu
  have h4 : r^4 ≤ u*r^3 := by
    calc _ = r*r^3 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hru (pow_nonneg hr _)
  have h5 : r^5 ≤ u^2*r^3 := by
    calc _ = r^2*r^3 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hru 2) (pow_nonneg hr _)
  have h4' := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (fourth i:ℝ) by exact_mod_cast (higher_nonneg i).1)
  have h5' := mul_le_mul_of_nonneg_left h5 (show 0 ≤ (fifth i:ℝ) by exact_mod_cast (higher_nonneg i).2)
  have hpoly : MainFinal.midPoly (pieceWeights i) (pieceInputs i) (MiddleRefinement.noFoldConsts (matchingPrices i))
      (pieceStart i) (blockLeast b) =
    (matchTwo i:ℝ)*r^2 + ((matchThree i:ℝ)-(fourth i:ℝ)*u-(fifth i:ℝ)*u^2)*r^3 +
      (fourth i:ℝ)*r^4 + (fifth i:ℝ)*r^5 := by
    rw [MainFinal.midPoly, ← blockScale_eq_inv_sqrt]
    simp only [coefS2, coefS3, coefS4, coefS5, coefA2, coefA3, coefA4, gS, gA, rXof,
      matchingPrices, prices, MiddleRefinement.noFoldConsts, matchTwo, matchThree, fourth, fifth, u, radius,
      pieceWeights, CompletionRecord.weights, CompletionRecord.w, CompletionRecord.v,
      pieceInputs, CompletionRecord.inputs]
    push_cast
    dsimp only [r]
    ring
  rw [hpoly]
  change _ ≤ (matchTwo i:ℝ)*r^2 + (matchThree i:ℝ)*r^3
  linear_combination h4' + h5'

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
