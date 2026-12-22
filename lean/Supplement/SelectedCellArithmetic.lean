module

public import Supplement.SelectedCellPlan
public import Supplement.SelectedCellGeometry

/-! Soundness of the interval evaluation of a single selected cell. -/

@[expose] public section
namespace Sarkozy.RecordInduction.Selected.StagePrice.Cells
open Finset ChargeIntervals.Fixed

theorem checkedLog (digits n : ℕ) (hn : 0 < n) (hc : logChecks digits n = true) :
    Fits (logBox digits) (Real.log n) := by
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp hc
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  exact fits_bound ((Real.le_log_iff_exp_le hp).mpr (by simpa using of_below (fits_exp (fits_point _)) lo))
    ((Real.log_le_iff_le_exp hp).mpr (by simpa using of_above (fits_exp (fits_point _)) hi))

private theorem poly_sound {z : B} {t : ℝ} (hz : Fits z t) (n start : ℕ) :
    Fits (poly z start n) (∑ k ∈ range n, t^(k+1)/((start:ℝ)+k+1)) := by
  induction n generalizing start with
  | zero => simpa [poly] using fits_point 0
  | succ n ih =>
    have h := fits_times hz (fits_plus (fits_point (1/((start:ℚ)+1))) (ih (start+1)))
    apply Eq.mp (congrArg (Fits (poly z start (n+1))) ?_) h
    rw [sum_range_succ',mul_add,mul_sum]
    push_cast
    simp only [add_zero, pow_one]
    rw [add_comm]
    congr 1
    · apply sum_congr rfl
      intro j _
      rw [mul_div_assoc', ← pow_succ']
      ring
    · ring

private theorem logQ_sound {z : B} {t : ℝ} (hz : Fits z t) : Fits (logQ z) (logMajor t) := by
  have h := fits_plus (poly_sound hz 20 0) (fits_times (fits_point 2) (fits_power hz 21))
  simpa only [logQ, logMajor, Nat.cast_zero, zero_add, Rat.cast_ofNat] using h

private theorem const2 : Fits (pt 2) (2:ℝ) := by simpa using fits_point 2
private theorem const1 : Fits (pt 1) (1:ℝ) := by simpa using fits_point 1
private theorem half : Fits (pt (1/2)) (1/2:ℝ) := by simpa using fits_point (1/2)
private theorem negHalf : Fits (pt (-1/2)) (-1/2:ℝ) := by simpa using fits_point (-1/2)

theorem price_sound {v : B} {V : ℝ} (hv : Fits v V) :
    let n : ℕ := ⌊570/V⌋₊
    Fits (pricePair v).1 (Real.exp (2*(anchor:ℝ)*n*V)) ∧
      Fits (pricePair v).2 (Real.exp (2*(anchor:ℝ)*n*V)/n) := by
  intro n
  have h570 : Fits (pt 570) (570:ℝ) := by simpa using fits_point 570
  have hn := fits_floor (fits_quotient h570 hv)
  have ha : Fits (pt (2*anchor)) (2*(anchor:ℝ)) := by simpa using fits_point (2*anchor)
  have hp := fits_exp (fits_times (fits_times ha hn) hv)
  exact ⟨hp,fits_quotient hp hn⟩

/-- Inputs for the cell evaluation, in the same order as the geometric formula. -/
theorem cell_sound (G : Grid) (j : ℕ) (three : Bool) (u v pi g prev e : ℝ)
    (hu : Fits (coord G j) u) (hv : Fits (coord G (j+1)) v)
    (hw : Fits (step G) (v-u)) (hpi : Fits (pricePair (coord G (j+1))).1 pi)
    (hg : Fits (pricePair (coord G (j+1))).2 g)
    (hp : Fits (if j=0 then pt 0 else (pricePair (coord G j)).2) prev)
    (he : Fits (div (pt (2411/5000000)) (logBox G.logX)) e) :
    Fits (cell G three j) (term three u v pi g (max 0 (g-prev)) e) := by
  let w := v-u
  have hz := fits_times half hw
  have hf := fits_exp (fits_times negHalf hw)
  have hfade : -(1/2*w) = -1/2*w := by ring
  have hfrac := fits_quotient (fits_minus const1 (fits_times (fits_plus const1 hz) hf)) hz
  have hc := fits_plus (fits_quotient (fits_times const2 (fits_minus (fits_minus const1 hf) hfrac)) hu)
    (fits_quotient (fits_times const2 hfrac) hv)
  have hleft : 2 * (1-Real.exp (-1/2*w) - (1-(1+(1/2)*w)*Real.exp (-1/2*w))/((1/2)*w)) =
      UpperPrice.chordLeft (1/2) w := by
    unfold UpperPrice.chordLeft UpperPrice.chordFraction
    rw [hfade]
    ring
  have hright : 2 * ((1-(1+(1/2)*w)*Real.exp (-1/2*w))/((1/2)*w)) = UpperPrice.chordRight (1/2) w := by
    unfold UpperPrice.chordRight UpperPrice.chordFraction
    rw [hfade]
    ring
  change Fits _ (2*(1-Real.exp (-1/2*w)-(1-(1+(1/2)*w)*Real.exp (-1/2*w))/((1/2)*w))/u +
    2*((1-(1+(1/2)*w)*Real.exp (-1/2*w))/((1/2)*w))/v) at hc
  rw [hleft,hright] at hc
  have hj := fits_positivePart (fits_minus hg hp)
  have hi := logQ_sound (fits_quotient hw hv)
  have hres := fits_times hpi (fits_exp (fits_times (fits_point (-1)) hu))
  have hmain := fits_times (fits_plus half he) hg
  have hedge := fits_quotient (fits_times (fits_times const2 he) hj) hu
  cases three
  · have H := fits_times const1 (fits_plus (fits_plus hres (fits_times hmain hi)) hedge)
    simpa only [cell, term, Bool.false_eq_true, ↓reduceIte, Rat.cast_neg, Rat.cast_one,
      neg_one_mul, sub_self, zero_mul, neg_zero, Real.exp_zero, one_mul] using H
  · have H := fits_times (fits_exp (fits_times negHalf hu)) (fits_plus (fits_plus hres (fits_times hmain hc)) hedge)
    have hs : -(((3:ℝ)/2-1)*u) = -1/2*u := by ring
    simpa only [cell, term, ↓reduceIte, hs, Rat.cast_neg, Rat.cast_one, neg_one_mul, w] using H

end Sarkozy.RecordInduction.Selected.StagePrice.Cells
