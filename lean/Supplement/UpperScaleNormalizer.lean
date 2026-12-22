module

public import Sarkozy.UpperComparison.Ledger
public import Supplement.UpperScaleRecords

/-!
# The upper reference normalizer after the low-band reweighting

Every reserved weight and every ordinary weight except LL is multiplied by the
band factor. Ordinary LL has a single accepting record of degree zero. The full
mass becomes `1 + h * (P - 1)`, whereas the entire comparison numerator at
fixed changed-record coefficients is multiplied by `h`.
-/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.UpperScale

open Sarkozy.PartV Sarkozy.UpperComparison Sarkozy.UpperRecords

/-- The transformation from the original completion weights to the final
upper-band weights. Both weights have ordinary LL entry one by construction. -/
structure WeightScaling (W W' : UpperWeights) (h : ℝ) : Prop where
  ordinary : ∀ a b, (a,b) ≠ (.L,.L) → W'.w a b = h * W.w a b
  reserved : ∀ a b, W'.v a b = h * W.v a b

variable {W W' : UpperWeights} {h : ℝ}

/-- Exact transformation of the full mass of the upper reference, at every argument. -/
theorem WeightScaling.normalizer (scaled : WeightScaling W W' h) (r : ℝ) :
    upPoly W' r = 1 + h * (upPoly W r - 1) := by
  classical
  let term (V : UpperWeights) (t : PType × PType) :=
    ((t.1.mult * t.2.mult : ℕ) : ℝ) * (V.w t.1 t.2 * r ^ (t.1.deg + t.2.deg) +
      V.v t.1 t.2 * r ^ (t.1.deg + t.2.deg + 1))
  have hterm (t : PType × PType) : term W' t = h * term W t +
      (if t = (.L,.L) then 1 - h else 0) := by
    by_cases ht : t = (.L,.L)
    · subst t
      simp [term, W.w_LL, W'.w_LL, scaled.reserved, PType.deg, PType.mult]
      ring
    · rw [ite_eq_right ht]
      dsimp only [term]
      rw [scaled.ordinary _ _ ht, scaled.reserved]
      ring
  change ∑ t, term W' t = 1 + h * ((∑ t, term W t) - 1)
  simp_rw [hterm]
  rw [sum_add_distrib, ← mul_sum]
  simp
  ring

private theorem ll_kept : ∀ ρ : UpIdx, ρ.1 = true → ρ.2.1 = (.L,.L) → upperFate ρ = .kept := by
  decide +kernel

private theorem scaled_weight (scaled : WeightScaling W W' h) {ρ : UpIdx}
    (hf : upperFate ρ ≠ .kept) : upperWeight W' ρ = h * upperWeight W ρ := by
  rcases ρ with ⟨b,s,φ⟩
  cases b
  · exact scaled.reserved _ _
  · exact scaled.ordinary _ _ (fun hs => hf (ll_kept (true, ⟨s,φ⟩) rfl hs))

/-- Every symmetric and skew comparison numerator receives the same factor.
This statement allows arbitrary nonnegative changed-record coefficients. -/
theorem WeightScaling.comparison (scaled : WeightScaling W W' h) (Cs Ca : UpIdx → ℝ)
    (hs : ∀ i, 0 ≤ Cs i) (ha : ∀ i, 0 ≤ Ca i) (r : ℝ) (i : UpIdx) :
    (upperLedger W' Cs Ca hs ha).symCoef r i = h * (upperLedger W Cs Ca hs ha).symCoef r i ∧
    (upperLedger W' Cs Ca hs ha).skewCoef r i = h * (upperLedger W Cs Ca hs ha).skewCoef r i := by
  simp only [RecordLedger.symCoef, RecordLedger.skewCoef, upperLedger]
  cases hf : upperFate i with
  | kept => simp
  | changed =>
    rw [scaled_weight scaled (show upperFate i ≠ .kept by simp [hf])]
    constructor <;> ring
  | deleted =>
    rw [scaled_weight scaled (show upperFate i ≠ .kept by simp [hf])]
    constructor <;> ring

/-- The exact ratio pricing the corrected law, including its denominator. -/
theorem WeightScaling.normalized_comparison (scaled : WeightScaling W W' h)
    (Cs Ca : UpIdx → ℝ) (hs : ∀ i, 0 ≤ Cs i) (ha : ∀ i, 0 ≤ Ca i) (r : ℝ) :
    let old := upperLedger W Cs Ca hs ha
    let current := upperLedger W' Cs Ca hs ha
    (∑ i, current.symCoef r i) / upPoly W' r =
      h / (1 + h * (upPoly W r - 1)) * ∑ i, old.symCoef r i ∧
    (∑ i, current.skewCoef r i) / upPoly W' r =
      h / (1 + h * (upPoly W r - 1)) * ∑ i, old.skewCoef r i := by
  dsimp only
  rw [scaled.normalizer]
  simp_rw [(scaled.comparison Cs Ca hs ha r _).1, (scaled.comparison Cs Ca hs ha r _).2, ← mul_sum]
  constructor <;> ring

/-- The real weights assigned by each final completion record obey the
transformation in the normalizer and comparison formulas above. -/
theorem band_scaling (i : Fin 310) :
    WeightScaling (bandWeights i) (weights i) (factor i : ℝ) := by
  constructor
  · intro a b hab
    have h := ordinary_weight i a b
    rw [ite_eq_right hab] at h
    change ((record i).w a b : ℝ) = (factor i : ℝ) * ((base i).w a b : ℝ)
    exact_mod_cast h
  · intro a b
    change ((record i).v a b : ℝ) = (factor i : ℝ) * ((base i).v a b : ℝ)
    exact_mod_cast reserved_weight i a b

theorem band_normalizer (i : Fin 310) (r : ℝ) :
    upPoly (weights i) r =
      1 + (factor i : ℝ) * (upPoly (bandWeights i) r - 1) :=
  (band_scaling i).normalizer r

/-- The downward square-root approximation used at the upper endpoint of a band. -/
noncomputable def certificateRadius (y : ℕ) : ℝ :=
  (Nat.sqrt (10^200 / y) : ℝ) / 10^100

theorem certificateRadius_le {b y : ℕ} (hb : 0 < b) (hby : b ≤ y) :
    certificateRadius y ≤ (Real.sqrt b)⁻¹ := by
  let n := Nat.sqrt (10^200 / y)
  have h : n ^ 2 * b ≤ 10^200 :=
    (Nat.mul_le_mul (Nat.sqrt_le' _) hby).trans (Nat.div_mul_le_self _ _)
  have hR : (n : ℝ)^2 * b ≤ (10 : ℝ)^200 := by exact_mod_cast h
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hs := Real.sq_sqrt hb'.le
  have hsq : ((n : ℝ) * Real.sqrt b)^2 ≤ ((10 : ℝ)^100)^2 := by
    rw [mul_pow, hs, ← pow_mul]
    exact hR
  have hprod : (n : ℝ) * Real.sqrt b ≤ (10 : ℝ)^100 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg b), sq_nonneg ((10 : ℝ)^100 - (n : ℝ)*Real.sqrt b)]
  rw [← one_div, le_div_iff₀ (Real.sqrt_pos.mpr hb')]
  change (n : ℝ) / 10^100 * Real.sqrt b ≤ 1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
  exact hprod

private theorem upPoly_mono (W : UpperWeights) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    upPoly W r ≤ upPoly W s := by
  apply sum_le_sum
  intro t _
  gcongr
  · exact W.w_nonneg _ _
  · exact W.v_nonneg _ _

/-- The rounding in the portable price calculation bounds the normalized
factor of a block with least prime `b` and upper band endpoint `y`. -/
theorem rounded_factor_le_bound (i : Fin 310) {b y : ℕ} (hb : 0 < b) (hby : b ≤ y) :
    (factor i : ℝ) / upPoly (weights i) (Real.sqrt b)⁻¹ ≤
      (factor i : ℝ) * (((⌈(10 : ℝ)^30 /
        (1 + (factor i : ℝ) * (upPoly (bandWeights i) (certificateRadius y) - 1))⌉ : ℤ) : ℝ) / 10^30) := by
  have hr : 0 ≤ certificateRadius y := by unfold certificateRadius; positivity
  have hm := upPoly_mono (weights i) hr (certificateRadius_le hb hby)
  have hp : 0 < upPoly (weights i) (certificateRadius y) := one_pos.trans_le (one_le_upPoly _ hr)
  have hh : (0 : ℝ) ≤ factor i := by
    by_cases hlo : i.val < 301
    · rw [factor, ite_eq_left hlo]
      exact_mod_cast (checked i hlo).2.2.1.le
    · simp [factor, hlo]
  rw [← band_normalizer]
  have hceil := Int.le_ceil ((10 : ℝ)^30 / upPoly (weights i) (certificateRadius y))
  have hrecip : 1 / upPoly (weights i) (certificateRadius y) ≤
      (⌈(10 : ℝ)^30 / upPoly (weights i) (certificateRadius y)⌉ : ℤ) / (10 : ℝ)^30 := by
    rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, one_mul]
    exact hceil
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left ((one_div_le_one_div_of_le hp hm).trans hrecip) hh

end Sarkozy.RecordInduction.UpperScale
