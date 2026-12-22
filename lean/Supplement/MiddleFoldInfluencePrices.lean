module

public import Supplement.MiddleRowPrimeGates
public import Sarkozy.Influence.Weil

/-! Scalar Schur bounds for the two-layer fold at the selected middle pieces.
Two adjacent free labels and one nonadjacent free label contribute to each row. -/

@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRow.FoldInfluence

open Sarkozy.Influence Sarkozy.PartV

/-- Relative count error for signed extensions with two roots among six labels. -/
noncomputable def omega₂ (p : ℕ) : ℝ := 25 * rp p ^ 2

private theorem start_checks : ∀ i : Fin 33,
    4000 ≤ (pieceStart i).sqrt ∧ (4:ℚ) ≤ foldCoeff i .two ∧
      31 ≤ (foldCoeff i .two - 4) * ((pieceStart i).sqrt : ℚ) := by decide +kernel

theorem radius_le {p : ℕ} (i : Fin 33) (hp : pieceStart i ≤ p) :
    (4000:ℝ) ≤ √(p:ℝ) ∧ rp p ≤ 1/4000 := by
  have hs : ((pieceStart i).sqrt:ℝ) ≤ √(p:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (Nat.sqrt_le' _).trans hp
  have hb : (4000:ℝ) ≤ (pieceStart i).sqrt := by exact_mod_cast (start_checks i).1
  have hs' := hb.trans hs
  exact ⟨hs', one_div_le_one_div_of_le (by norm_num) hs'⟩

/-- The exact influence entries total at most 5r on all four free coordinates,
and at most (4+5r)r across the two outer chambers. -/
theorem row_prices {p : ℕ} (i : Fin 33) (hp : pieceStart i ≤ p) :
    0 ≤ omega₂ p ∧ omega₂ p < 1 ∧
      Hw (omega₂ p) * (4*rp p + 8*(rp p)^2) ≤ 5*rp p ∧
      Hw (omega₂ p) * (4*rp p + 4*(rp p)^2) ≤ (4+5*rp p)*rp p := by
  let r := rp p
  let w := omega₂ p
  have hr : 0 ≤ r := rp_nonneg _
  have hr' : r ≤ 1/4000 := (radius_le i hp).2
  have hw : w = 25*r^2 := rfl
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hwr : w ≤ r/100 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr')]
  have hw1 : w < 1/1000 := by linarith
  have hH : Hw w ≤ 1+4*w := by
    unfold Hw
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]
    have h4 : 0 ≤ 4*w^3 := by positivity
    nlinarith [mul_nonneg hw0 (show 0 ≤ 1-7*w by linarith)]
  have hH' : Hw w ≤ 1+r/8 := by linarith
  refine ⟨hw0,by linarith,?_,?_⟩
  · change Hw w * (4*r+8*r^2) ≤ 5*r
    calc _ ≤ (1+r/8)*(4*r+8*r^2) := mul_le_mul_of_nonneg_right hH' (by positivity)
      _ ≤ 5*r := by
          have hsq := mul_nonneg hr (show 0 ≤ 1/4000-r by linarith)
          have hcu := mul_nonneg (sq_nonneg r) (show 0 ≤ 1/4000-r by linarith)
          nlinarith
  · change Hw w * (4*r+4*r^2) ≤ (4+5*r)*r
    calc _ ≤ (1+r/8)*(4*r+4*r^2) := mul_le_mul_of_nonneg_right hH' (by positivity)
      _ ≤ (4+5*r)*r := by
          nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ 1-r by linarith)]

/-- The Schur remainder for the full free set fits in the certified coefficient. -/
theorem schur_price {p : ℕ} (i : Fin 33) (hp : pieceStart i ≤ p) :
    (4+5*rp p)*rp p + (5*rp p)^2/(1-5*rp p) ≤
      (foldCoeff i .two:ℝ)*(√(p:ℝ))⁻¹ := by
  let r := rp p
  let s := √(p:ℝ)
  have hr : 0 ≤ r := rp_nonneg _
  obtain ⟨hs,hr'⟩ := radius_le i hp
  have hden : 0 < 1-5*r := by dsimp [r]; linarith
  have hrem : (5*r)^2/(1-5*r) ≤ 26*r^2 := by
    rw [div_le_iff₀ hden]
    nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ 1-130*r by dsimp [r]; linarith)]
  have hs' : ((pieceStart i).sqrt:ℝ) ≤ s := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (Nat.sqrt_le' _).trans hp
  have ha : (4:ℝ) ≤ foldCoeff i .two := by exact_mod_cast (start_checks i).2.1
  have hgate := (Rat.cast_le (K := ℝ)).mpr (start_checks i).2.2
  push_cast at hgate
  have hprod : 31 ≤ ((foldCoeff i .two:ℝ)-4) * s :=
    hgate.trans (mul_le_mul_of_nonneg_left hs' (by linarith))
  have hprice : 4+31*r ≤ (foldCoeff i .two:ℝ) := by
    change 4+31*(1/s) ≤ _
    have hs0 : 0 < s := by dsimp only [s]; linarith
    rw [mul_one_div, ← le_sub_iff_add_le', div_le_iff₀ hs0]
    exact hprod
  change (4+5*r)*r + (5*r)^2/(1-5*r) ≤ (foldCoeff i .two:ℝ) * (√(p:ℝ))⁻¹
  calc _ ≤ (4+31*r)*r := by linarith only [hrem,show (4+31*r)*r = (4+5*r)*r + 26*r^2 by ring]
    _ ≤ (foldCoeff i .two:ℝ)*r := mul_le_mul_of_nonneg_right hprice hr
    _ = _ := by simp only [r,rp,one_div]

/-- The graded signed-extension error bounds up to degrees two and three.
The connectivity estimate only needs a bound strictly below one. -/
theorem count_prices {p : ℕ} (i : Fin 33) (hp : pieceStart i ≤ p) :
    (∀ t ≤ 2, (Labellings.gradedA t * √(p:ℝ) + Labellings.gradedB t + 2^t*6)/p ≤ omega₂ p) ∧
    (∀ t ≤ 3, (Labellings.gradedA t * √(p:ℝ) + Labellings.gradedB t + 2^t*12)/p ≤ 1/2) := by
  have hs := (radius_le i hp).1
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ p by positivity)
  have hp0 : (0:ℝ) < p := by nlinarith [mul_self_nonneg (√(p:ℝ)-4000)]
  have hw : omega₂ p = 25/(p:ℝ) := by
    unfold omega₂ rp
    rw [div_pow, one_pow, hsq, mul_one_div]
  constructor
  · intro t ht
    rw [hw, div_le_div_iff_of_pos_right hp0]
    interval_cases t <;> norm_num [Labellings.gradedA, Labellings.gradedB]
  · intro t ht
    rw [div_le_iff₀ hp0]
    have hlarge := mul_nonneg (show 0 ≤ √(p:ℝ)-4000 by linarith) (show 0 ≤ √(p:ℝ) by positivity)
    interval_cases t <;> norm_num [Labellings.gradedA, Labellings.gradedB] <;> linarith

end Sarkozy.RecordInduction.MiddleRow.FoldInfluence
