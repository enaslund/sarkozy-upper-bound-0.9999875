module

public import Supplement.SelectedMiddleL10Bound
public import Supplement.SelectedMiddleL10GridData
public import Supplement.ChargeFixedExp
public import Sarkozy.ExtractionK.CompressedAnti
public import Mathlib.Analysis.Rat.NatSqrt.Real

/-! The full L10 physical nonstar coefficient at the selected middle starts.
The fixed-point enclosure uses a 400-bit grid. At each start it fits inside
the two published 60-significant-digit endpoints. -/
@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRoot.L10.Grid

open Finset Sarkozy.PartV Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings
open Sarkozy.MiddlePrimeInputs

private noncomputable def coefficient (p : ℕ) : ℝ :=
  cmpLambda0 cut.halfGraph cut.sgn p 3 (TraceMixing.coarseErr p 1 3) 2 *
    (8 * Real.exp (cmpGamma p 3 2 * 4) + Real.sqrt 2 * Real.exp (cmpGamma p 3 2 * 3))

private theorem scaled_eq {p : ℕ} (hp : 0 < p) : (p : ℝ) * nonstarPrice p = coefficient p := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold nonstarPrice coefficient
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hp',one_mul]

private theorem leaf_error (p : ℕ) :
    leafEhat cut.halfGraph p 3 = TraceMixing.coarseErr p 1 3 := by
  have hd : univ.sup (rowsDeg0 cut.halfGraph) = 1 := by decide +kernel
  rw [leafEhat,hd]
  norm_num [TraceMixing.coarseErr,coarseError,coarseH,inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  ring

/-- The price after multiplying by p decreases throughout the middle range. -/
theorem scaled_price_antitone {X p : ℕ} (hX : 2^24 ≤ X) (hp : X ≤ p) :
    (p : ℝ) * nonstarPrice p ≤ (X : ℝ) * nonstarPrice X := by
  have hX₀ : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hXp : (X : ℝ) ≤ p := by exact_mod_cast hp
  have hE : leafEhat cut.halfGraph X 3 < 1 := by
    rw [leaf_error]; exact hehat1_mid .l10 hX
  have hL := cmpLambda0_anti cut.halfGraph cut.sgn 3 2 hX₀ hXp hE
  have he (j : Half) : coarseError (rowsDeg0 cut.halfGraph j) X 3 < 1 :=
    (coarseError_le_leafEhat cut.halfGraph X 3 j).trans_lt hE
  have hL₀ : 0 ≤ cmpLambda0 cut.halfGraph cut.sgn X 3 (leafEhat cut.halfGraph X 3) 2 := by
    unfold cmpLambda0
    exact div_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg (sq_nonneg _) (prod_nonneg fun j _ => (sub_pos.mpr (he j)).le))
  rw [leaf_error,leaf_error] at hL
  rw [leaf_error] at hL₀
  have hg := cmpGamma_anti hX₀ hXp 3 2
  have exp_le (b : ℝ) (hb : 0 ≤ b) :
      Real.exp (cmpGamma p 3 2 * b) ≤ Real.exp (cmpGamma X 3 2 * b) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hg hb)
  rw [scaled_eq (by omega),scaled_eq (by omega)]
  exact mul_le_mul hL (add_le_add (mul_le_mul_of_nonneg_left (exp_le 4 (by norm_num)) (by norm_num))
    (mul_le_mul_of_nonneg_left (exp_le 3 (by norm_num)) (Real.sqrt_nonneg _))) (by positivity) hL₀

private theorem degrees_prod (f : ℕ → ℝ) :
    (∏ a : Half, f (rowsDeg0 cut.halfGraph a)) = f 1 * f 0 * f 1 := by
  have deg : ∀ i : Fin 3, rowsDeg0 cut.halfGraph (v i) = ![1,0,1] i := by decide +kernel
  have h := Equiv.prod_comp (ordMid .l10) (fun a => f (rowsDeg0 cut.halfGraph a))
  change (∏ i : Fin 3, f (rowsDeg0 cut.halfGraph (v i))) = _ at h
  rw [← h,Fin.prod_univ_three,deg,deg,deg]
  rfl

private theorem error_zero (p : ℕ) : coarseError 0 p 3 = 3 / (p : ℝ) := by
  norm_num [coarseError,coarseH,inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  ring

private theorem error_one (p : ℕ) : coarseError 1 p 3 = 6 / (p : ℝ) := by
  norm_num [coarseError,coarseH,inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  ring

private def rationalFactor (p : ℕ) : ℚ :=
  let a : ℚ := 6 / (p : ℚ)
  let b : ℚ := 3 / (p : ℚ)
  let R := (1+a)/(1-a) * ((1+b)/(1-b)) * ((1+a)/(1-a))
  R^2 / ((1-a)^2 * ((1-a)*(1-b)*(1-a)))

private theorem coefficient_formula (p : ℕ) :
    coefficient p =
      (rationalFactor p : ℝ) * Real.exp (52 / (p : ℝ)) *
        (8 * Real.exp ((3 / (p : ℝ) + (Real.sqrt p)⁻¹ / 2) * 4) +
          Real.sqrt 2 * Real.exp ((3 / (p : ℝ) + (Real.sqrt p)⁻¹ / 2) * 3)) := by
  have js : cmpJsp cut.halfGraph cut.sgn = 52 := by
    have h : (∑ i : Half, ∑ j : Half, (2:ℕ)^(cmpDeg cut.halfGraph cut.sgn i +
      rowsCU cut.halfGraph cut.sgn i j + rowsCU cut.halfGraph cut.sgn j i)) = 52 := by decide +kernel
    unfold cmpJsp
    exact_mod_cast h
  have hR := degrees_prod (fun d => (1 + coarseError d p 3) / (1 - coarseError d p 3))
  have hD := degrees_prod (fun d => 1 - coarseError d p 3)
  have hE : TraceMixing.coarseErr p 1 3 = 6 / (p : ℝ) := by
    norm_num [TraceMixing.coarseErr]
    ring
  have hg : cmpGamma p 3 2 = 3 / (p : ℝ) + (Real.sqrt p)⁻¹ / 2 := by
    norm_num [cmpGamma,inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
    ring
  unfold coefficient cmpLambda0 rowsR
  simp only [Nat.cast_ofNat]
  rw [hR,hD,error_zero,error_one,js,hE,hg,inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  rw [show (p : ℝ)⁻¹ * 52 = 52 / (p : ℝ) by ring]
  unfold rationalFactor
  push_cast
  ring

open ChargeIntervals.Fixed

private def sqrtPrecision : ℕ := 10^90

private def sqrtBox (p : ℕ) : B :=
  let lo := p.ratSqrt sqrtPrecision
  bound lo (lo + 1 / (sqrtPrecision : ℚ))

private theorem fits_sqrtBox (p : ℕ) : Fits (sqrtBox p) (Real.sqrt p) := by
  have hp : 0 < sqrtPrecision := by decide
  apply fits_bound (Nat.ratSqrt_le_realSqrt p hp)
  rw [Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  exact (Nat.realSqrt_lt_ratSqrt_add_inv_prec p hp).le

private def coefficientBox (p : ℕ) : B :=
  let γ := add (pt (3 / (p : ℚ))) (div (recip (sqrtBox p)) (pt 2))
  let sector := add (mul (pt 8) (exp (mul γ (pt 4)))) (mul (sqrtBox 2) (exp (mul γ (pt 3))))
  mul (mul (pt (rationalFactor p)) (exp (pt (52 / (p : ℚ))))) sector

private theorem coefficient_fits (p : ℕ) : Fits (coefficientBox p) (coefficient p) := by
  rw [coefficient_formula]
  have hg := fits_plus (fits_point (3 / (p : ℚ)))
    (fits_quotient (fits_inv (fits_sqrtBox p)) (fits_point 2))
  have h := fits_times (fits_times (fits_point (rationalFactor p)) (fits_exp (fits_point (52 / (p : ℚ)))))
    (fits_plus (fits_times (fits_point 8) (fits_exp (fits_times hg (fits_point 4))))
      (fits_times (fits_sqrtBox 2) (fits_exp (fits_times hg (fits_point 3)))))
  push_cast at h
  exact h

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
private theorem interval_checks : ∀ i : Fin 33,
    above (coefficientBox (entry i).start) ((entry i).start * rawLower i) = true ∧
    below (coefficientBox (entry i).start) ((entry i).start * rawUpper i) = true := by
  decide +kernel

/-- Both native endpoints enclose the raw price at all 33 selected starts. -/
theorem native_interval (i : Fin 33) :
    (rawLower i : ℝ) ≤ nonstarPrice (pieceStart i) ∧
      nonstarPrice (pieceStart i) ≤ (rawUpper i : ℝ) := by
  have checks := interval_checks i
  rw [entry_start] at checks
  have lo := of_above (coefficient_fits _) checks.1
  have hi := of_below (coefficient_fits _) checks.2
  have hX := pieceStart_ge i
  have hX₀ : (0 : ℝ) < pieceStart i := by exact_mod_cast (show 0 < pieceStart i by omega)
  rw [← scaled_eq (by omega)] at lo hi
  push_cast at lo hi
  exact ⟨le_of_mul_le_mul_left lo hX₀,le_of_mul_le_mul_left hi hX₀⟩

/-- Every p above the selected start satisfies its certified coefficient cap. -/
theorem scaled_price_le (i : Fin 33) {p : ℕ} (hp : pieceStart i ≤ p) :
    (p : ℝ) * nonstarPrice p ≤ (coefficientUpper i : ℝ) := by
  apply (scaled_price_antitone (pieceStart_ge i) hp).trans
  unfold coefficientUpper
  push_cast
  exact mul_le_mul_of_nonneg_left (native_interval i).2 (Nat.cast_nonneg _)

/-- The selected grid bound on the actual one-prime nonstar form. -/
theorem physical_nonstar_grid (i : Fin 33) {p : ℕ} [Fact p.Prime] (hp : pieceStart i ≤ p)
    (w : WeilBound (ZMod p)) (f g : (Half → ZMod p) → ℝ) :
    let μ := graphLaw cut.halfGraph (half_nonempty (by have := pieceStart_ge i; omega) w)
    |μ.expect (fun x => f x * μ.expect (fun y => SpectralD.Cx.nsKer cut x y * g y))| ≤
      (coefficientUpper i : ℝ) / p * Real.sqrt (μ.expect (fun x => f x^2)) *
        Real.sqrt (μ.expect (fun y => g y^2)) := by
  have hX := pieceStart_ge i
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hprice : nonstarPrice p ≤ (coefficientUpper i : ℝ) / p := by
    rw [le_div_iff₀ hp₀,mul_comm]
    exact scaled_price_le i hp
  exact (physical_nonstar (hX.trans hp) w _ f g).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hprice (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

end Sarkozy.RecordInduction.MiddleRoot.L10.Grid
