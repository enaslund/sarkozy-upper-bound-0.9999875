module

public import Sarkozy.MainFinal.FinalUpperAssignments
public import Sarkozy.Misc.CellSummation

/-!
# The integral weights in the upper-band charge calculation

The variables `z`, `fade` and `f` in `certificates/root_caps/prices.py`
evaluate the integral of the two affine basis functions on a log cell.
The theorem for `Misc.cellIntegral` includes the change of variables from
the original prime scale and the exponential factor at the left endpoint.
-/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrice

/-- The verifier's `f` at the scaled width `z = αh`. -/
noncomputable def chordFraction (z : ℝ) : ℝ := (1 - (1 + z) * Real.exp (-z)) / z

/-- Integrated coefficient of the value at the left endpoint, before the
factor `exp(-αu)`. -/
noncomputable def chordLeft (α h : ℝ) : ℝ :=
  (1 - Real.exp (-(α * h)) - chordFraction (α * h)) / α

/-- Integrated coefficient of the value at the right endpoint. -/
noncomputable def chordRight (α h : ℝ) : ℝ := chordFraction (α * h) / α

/-- Integrate affine data with arbitrary real endpoint values on a shifted
log cell. Specializing the values to `(1,0)` and `(0,1)` gives each weight. -/
theorem integral_exp_chord {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (u a b : ℝ) :
    (∫ t in u..u+h, Real.exp (-(α*t)) * (a + (b-a) * (t-u) / h)) =
      Real.exp (-(α*u)) * (chordLeft α h * a + chordRight α h * b) := by
  let line (t : ℝ) := a + (b-a) * (t-u) / h
  let F (t : ℝ) := -Real.exp (-(α*t)) * (line t / α + (b-a) / h / α^2)
  have hder (t : ℝ) : HasDerivAt F (Real.exp (-(α*t)) * line t) t := by
    have hline : HasDerivAt line ((b-a) / h) t := by
      simpa [line] using ((((hasDerivAt_id t).sub_const u).const_mul (b-a)).div_const h).const_add a
    have hexp := (((hasDerivAt_id t).const_mul α).neg.exp).neg
    have hf := hexp.mul ((hline.div_const α).add_const ((b-a) / h / α^2))
    apply hf.congr_deriv
    dsimp only [Pi.neg_apply, id_eq]
    field_simp [hα.ne', hh.ne']
    ring
  have hint : IntervalIntegrable (fun t => Real.exp (-(α*t)) * line t)
      MeasureTheory.volume u (u+h) := by
    apply Continuous.intervalIntegrable
    dsimp [line]
    fun_prop
  rw [show (∫ t in u..u+h, Real.exp (-(α*t)) * (a + (b-a) * (t-u) / h)) =
      F (u+h) - F u from intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) hint]
  dsimp only [F, line, chordLeft, chordRight, chordFraction]
  rw [show -(α*(u+h)) = -(α*u) + -(α*h) by ring, Real.exp_add]
  field_simp [hα.ne', hh.ne']
  ring

/-- Integrating convexity of the reciprocal gives the verifier's two-endpoint
upper bound. The leading exponential is the value at the left of the cell. -/
theorem integral_exp_div_le_chord {u h α : ℝ} (hu : 0 < u) (hh : 0 < h) (hα : 0 < α) :
    (∫ t in u..u+h, Real.exp (-(α*t)) / t) ≤
      Real.exp (-(α*u)) * (chordLeft α h * (1/u) + chordRight α h * (1/(u+h))) := by
  rw [← integral_exp_chord hα hh u (1/u) (1/(u+h))]
  have huv : u ≤ u + h := by linarith
  have hn : ∀ t ∈ Set.Icc u (u+h), t ≠ 0 := fun _ ht => (hu.trans_le ht.1).ne'
  apply intervalIntegral.integral_mono_on huv
  · apply ContinuousOn.intervalIntegrable_of_Icc huv
    exact (by fun_prop : Continuous (fun t : ℝ => Real.exp (-(α*t)))).continuousOn.div
      continuous_id.continuousOn hn
  · apply Continuous.intervalIntegrable
    fun_prop
  · intro t ht
    let q := (t-u)/h
    have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr ht.1) hh.le
    have hq' : q ≤ 1 := (div_le_one hh).mpr (by linarith [ht.2])
    have hid : (1-q)*u + q*(u+h) = t := by dsimp [q]; field_simp; ring
    have h := MainFinal.inv_le_logCellChord hu (by linarith : 0 < u+h) hq hq'
    rw [hid] at h
    rw [← mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    refine h.trans_eq ?_
    dsimp only [q]
    ring

/-- Recover the paper's `I_j(s) = ∫ x^(-s)/log x dx` from the log-cell bound.
The script takes `s = d/2` with `3 ≤ d ≤ 7`. -/
theorem cellIntegral_le_price_chord {x y s : ℝ} (hx : 1 < x) (hxy : x < y) (hs : 1 < s) :
    Misc.cellIntegral s x y ≤
      Real.exp (-((s-1)*Real.log x)) *
        (chordLeft (s-1) (Real.log y - Real.log x) * (1 / Real.log x) +
         chordRight (s-1) (Real.log y - Real.log x) * (1 / Real.log y)) := by
  have hx₀ : 0 < x := lt_trans zero_lt_one hx
  have hy₀ := hx₀.trans hxy
  have hlogs : Real.log x < Real.log y := Real.log_lt_log hx₀ hxy
  have hchange := intervalIntegral.integral_comp_mul_deriv'
    (a := Real.log x) (b := Real.log y) (g := Misc.fs s)
    (fun t _ => Real.hasDerivAt_exp t) Real.continuous_exp.continuousOn
    (by rw [Set.uIcc_of_le hlogs.le, Real.image_exp_Icc, Real.exp_log hx₀, Real.exp_log hy₀]
        exact Misc.continuousOn_fs s hx)
  rw [Real.exp_log hx₀, Real.exp_log hy₀] at hchange
  unfold Misc.cellIntegral
  rw [← hchange]
  have heq (t : ℝ) : (Misc.fs s ∘ Real.exp) t * Real.exp t = Real.exp (-((s-1)*t)) / t := by
    simp only [Function.comp_apply, Misc.fs, Real.log_exp, ← Real.exp_mul]
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    ring
  simp_rw [heq]
  simpa only [add_sub_cancel] using
    integral_exp_div_le_chord (Real.log_pos hx) (sub_pos.mpr hlogs) (sub_pos.mpr hs)

/-- The verifier initializes the radius as the reciprocal square root and
multiplies it by `exp(-step/2)` at each log cell. -/
theorem inv_sqrt_exp_step (u h : ℝ) :
    (Real.sqrt (Real.exp (u+h)))⁻¹ = (Real.sqrt (Real.exp u))⁻¹ * Real.exp (-h/2) := by
  simp only [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  ring

/-- The factor `power` at integer degree `d` is `r^(d-2)`. -/
theorem radiusPower {x : ℝ} (hx : 0 < x) {d : ℕ} (hd : 2 ≤ d) :
    (Real.sqrt x)⁻¹ ^ (d-2) = Real.exp (-((d/2-1 : ℝ)*Real.log x)) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, ← Real.exp_neg, ← Real.exp_nat_mul,
    Nat.cast_sub hd]
  congr 1
  push_cast
  ring

end Sarkozy.RecordInduction.UpperPrice
