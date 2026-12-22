module

public import Supplement.ChargeFixedSound

/-! A signed Taylor polynomial on an interval of radius 2^-42, followed by
48 outward squarings, certifies the exponentials and the inverse log tests. -/
@[expose] public section

namespace Sarkozy.RecordInduction.ChargeIntervals.Fixed

open Finset

theorem fits_taylor {t : B} {z : ℝ} (hz : Fits t z) (n : ℕ) :
    Fits (taylor t n) (∑ j ∈ range n, z^j / j.factorial) := by
  induction n with
  | zero => simpa only [taylor,sum_range_zero,Rat.cast_zero] using fits_point 0
  | succ n ih =>
    rw [sum_range_succ, taylor]
    simpa only [div_eq_mul_inv, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_inv, one_mul] using
      fits_plus ih (fits_times (fits_power hz n) (fits_point (1 / (n.factorial : ℚ))))

theorem fits_divideNat {a : Box} {x : ℝ} (h : Fits (some a) x) {n : ℕ} (hn : 0 < n) :
    Fits (some (divideNat a n)) (x/n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · apply le_trans _ (div_le_div_of_nonneg_right h.1 hn'.le)
    change ((a.l/(n:ℤ) : ℤ):ℝ)/D ≤ ((a.l:ℝ)/D)/n
    apply (div_le_div_of_nonneg_right (lower_div _ _ (by exact_mod_cast hn)) D_real.le).trans
    push_cast
    rw [div_right_comm]
  · apply (div_le_div_of_nonneg_right h.2 hn'.le).trans
    change ((a.u:ℝ)/D)/n ≤ ((-((-a.u)/(n:ℤ)) : ℤ):ℝ)/D
    apply le_trans _ (div_le_div_of_nonneg_right (upper_div _ _ (by exact_mod_cast hn)) D_real.le)
    push_cast
    rw [div_right_comm]

theorem fits_squareIter {b : Box} {x : ℝ} (hb : 0 ≤ b.l) (h : Fits (some b) x) (n : ℕ) :
    Fits (some (squareIter b n)) (x^(2^n)) ∧ 0 ≤ (squareIter b n).l := by
  induction n with
  | zero => simpa [squareIter] using And.intro h hb
  | succ n ih =>
    let z := squareIter b n
    have hz : 0 ≤ val z.l := div_nonneg (by exact_mod_cast ih.2) D_real.le
    have hx := hz.trans ih.1.1
    rw [pow_succ 2, pow_mul, pow_two]
    exact ⟨⟨(lo_corner (i := z.l) (j := z.l) le_rfl).trans (mul_self_le_mul_self hz ih.1.1),
            (mul_self_le_mul_self hx ih.1.2).trans (hi_corner (i := z.u) (j := z.u) le_rfl)⟩,
      Int.ediv_nonneg (mul_self_nonneg _) D_pos.le⟩

private theorem exp_ok (I : Box) (h : -(64*D) ≤ I.l ∧ I.u ≤ 64*D) : exp (some I) = (do
    let y ← add (taylor (some (divideNat I divisor)) 8) (bound (-smallError) smallError)
    if 0 ≤ y.l then return squareIter y halveCount else none) := by simp [exp,h]

attribute [local irreducible] squareIter taylor mul add pow

set_option exponentiation.threshold 512 in
theorem fits_exp {a : B} {x : ℝ} (hx : Fits a x) : Fits (exp a) (Real.exp x) := by
  cases a with | none => trivial | some a =>
  by_cases h : -(64*D) ≤ a.l ∧ a.u ≤ 64*D
  · rw [exp_ok a h]
    let z := x/divisor
    have hD : (0:ℝ) < divisor := by norm_num [divisor,halveCount]
    have bound64 : |x| ≤ 64 := by
      have hl := (val_mono h.1).trans hx.1
      have hu := hx.2.trans (val_mono h.2)
      have hgrid : (grid : ℝ) ≠ 0 := by exact_mod_cast (show 0 < grid by exact Nat.two_pow_pos _).ne'
      exact abs_le.mpr ⟨by simpa [val,D,hgrid,neg_div] using hl,
        by simpa [val,D,hgrid] using hu⟩
    have hz : |z| ≤ 1/(2:ℝ)^42 := by
      rw [abs_le] at bound64 ⊢
      dsimp [z, divisor, halveCount]
      norm_num at *; constructor <;> linarith
    have he := Real.exp_bound (hz.trans (by norm_num : 1/(2:ℝ)^42 ≤ 1)) (n := 8) (by decide)
    have hp := pow_le_pow_left₀ (abs_nonneg z) hz 8
    have hE : |Real.exp z - ∑ j ∈ range 8, z^j / j.factorial| ≤ (smallError:ℝ) := by
      apply he.trans
      norm_num [smallError] at hp ⊢
      linarith [pow_nonneg (abs_nonneg z) 8]
    have hrem := fits_bound (l := -smallError) (u := smallError)
      (by simpa only [Rat.cast_neg] using (abs_le.mp hE).1) (abs_le.mp hE).2
    have hzbox := fits_divideNat hx (n := divisor) (by norm_num [divisor,halveCount])
    have hs := fits_plus (fits_taylor hzbox 8) hrem
    change Fits _ ((∑ j ∈ range 8, z^j/j.factorial) + (Real.exp z - ∑ j ∈ range 8, z^j/j.factorial)) at hs
    rw [add_sub_cancel] at hs
    cases hy : add (taylor (some (divideNat a divisor)) 8) (bound (-smallError) smallError) with
    | none => trivial
    | some y =>
      rw [hy] at hs
      by_cases hyl : 0 ≤ y.l
      · have hev : Real.exp x = (Real.exp z)^(2^halveCount) := by
          rw [← Real.exp_nat_mul]
          congr 1
          change x = (divisor:ℝ) * (x/divisor)
          field_simp
        rw [hev]
        simpa [hyl] using (fits_squareIter hyl hs halveCount).1
      · simp [hyl,Fits]
  · simp [exp,h,Fits]

end Sarkozy.RecordInduction.ChargeIntervals.Fixed
