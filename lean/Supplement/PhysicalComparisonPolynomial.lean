module

public import Supplement.PhysicalComparisonCoefficients

/-! Convert the separate comparison polynomials from §21 to the two
degree charges used by the physical histogram. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
open Sarkozy.PartV Sarkozy.MiddleRecords Sarkozy.BlockSpecPaper Sarkozy.MainFinal Sarkozy.RecordExpansion
open CompletionData

noncomputable def componentPolynomial (e : ChangeType) (W : MiddleWeights) (I : MiddleInputs)
    (i : Fin 33) (r : ℝ) : ℝ :=
  let X := pieceStart i
  let q := 1/(X:ℝ)
  let κ := prices i
  match e with
  | .sym => coefS2 W (comparisonSymE i) * r^2 + coefS3 W I κ.sF * r^3 +
      coefS4 W (gS q) * r^4 + coefS5 W q * r^5
  | .skew => coefA2 W κ.ℓ κ.aE * r^2 + coefA3 W κ.aF (gA q (rXof X))*r^3 + coefA4 W q*r^4

theorem component_polynomial_le (e : ChangeType) (b : Blk) (i : Fin 33)
    (hb : (pieceStart i:ℝ) ≤ blockLeast b) :
    componentPolynomial e (pieceWeights i) (pieceInputs i) i (BlockSpecPaper.blockScale b) ≤
      (second e i:ℝ)*BlockSpecPaper.blockScale b^2+(third e i:ℝ)*BlockSpecPaper.blockScale b^3 := by
  let r := BlockSpecPaper.blockScale b
  let u := (radius i:ℝ)
  have hr : 0 ≤ r := (blockScale_pos b).le
  have hru : r ≤ u := by
    rw [show r = 1/Real.sqrt (blockLeast b:ℝ) from blockScale_eq_inv_sqrt b]
    have hu := invSqrt_le_rX (X := pieceStart i) (by
      exact le_trans (by decide : 1 ≤ PartV.Q3) (pieceStart_ge_Q3 i)) hb
    change _ ≤ ((1/((pieceStart i).sqrt:ℚ):ℚ):ℝ)
    simpa only [rXof, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using hu
  have h4 : r^4 ≤ u*r^3 := by
    calc _ = r*r^3 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hru (pow_nonneg hr _)
  have h5 : r^5 ≤ u^2*r^3 := by
    calc _ = r^2*r^3 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hru 2) (pow_nonneg hr _)
  have h4' := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (quartic e i:ℝ) by exact_mod_cast (comparisonSigns e i).2.2.1)
  have h5' := mul_le_mul_of_nonneg_left h5 (show 0 ≤ (quintic e i:ℝ) by exact_mod_cast (comparisonSigns e i).2.2.2)
  have hrepr : componentPolynomial e (pieceWeights i) (pieceInputs i) i r =
      (second e i:ℝ)*r^2 + (cubic e i:ℝ)*r^3 + (quartic e i:ℝ)*r^4 + (quintic e i:ℝ)*r^5 := by
    cases e <;>
      simp only [componentPolynomial, coefS2, coefS3, coefS4, coefS5, coefA2, coefA3, coefA4, gS, gA, rXof,
        prices, second, cubic, quartic, quintic, radius, pieceWeights, CompletionRecord.weights,
        CompletionRecord.w, CompletionRecord.v, pieceInputs, CompletionRecord.inputs] <;>
      push_cast <;> ring
  change componentPolynomial _ _ _ _ r ≤ _
  rw [hrepr]
  change _ ≤ (second e i:ℝ)*r^2 + (third e i:ℝ)*r^3
  simp only [third, Rat.cast_add, Rat.cast_mul, Rat.cast_pow]
  change _ ≤ (second e i:ℝ)*r^2 + ((cubic e i:ℝ) + (quartic e i:ℝ)*u + (quintic e i:ℝ)*u^2)*r^3
  linear_combination h4' + h5'

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
