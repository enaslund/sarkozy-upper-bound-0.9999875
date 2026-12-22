module

public import Supplement.UpperPriceCheck
public import Sarkozy.MainFinal.FinalUpperAssignments

/-! From local changed-state bounds and five band charges to the two direct upper prices. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.UpperPrice

open Sarkozy.PartV Sarkozy.UpperComparison Sarkozy.HsumProof

theorem mass_cast (i : Fin 310) (r : ℚ) :
    (massQ i r : ℝ) = upPoly (UpperRecords.bandWeights i) r := by
  unfold massQ upPoly
  push_cast
  rfl

/-- The verified squared radius inequality at the far end of each band
applies to every least prime in that band. -/
theorem radius_le (i : Fin 310) {b : ℕ} (hb : 0 < b) (hby : b ≤ (UpperScale.base i).stop) :
    (radiusQ i : ℝ) ≤ (Real.sqrt b)⁻¹ := by
  let n := (row i).radius
  have hn : n ^ 2 * b ≤ 10 ^ 50 :=
    (Nat.mul_le_mul_left _ hby).trans (checked i).1
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hR : (n : ℝ)^2 * b ≤ (10 : ℝ)^50 := by exact_mod_cast hn
  have hsq : ((n : ℝ) * Real.sqrt b)^2 ≤ ((10 : ℝ)^25)^2 := by
    rw [mul_pow, Real.sq_sqrt hb'.le, ← pow_mul]
    exact hR
  have hp : (n : ℝ) * Real.sqrt b ≤ (10 : ℝ)^25 := le_of_sq_le_sq hsq (by positivity)
  rw [← one_div, le_div_iff₀ (Real.sqrt_pos.mpr hb')]
  unfold radiusQ
  push_cast
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
  exact hp

theorem scale_nonneg (i : Fin 310) : 0 ≤ scaleQ i :=
  mul_nonneg (checked i).2.1 (by exact div_nonneg (Nat.cast_nonneg _) (by positivity))

/-- Verified rational upper normalizer, with the reweighted physical denominator. -/
theorem factor_le (i : Fin 310) {r : ℝ} (hr : (radiusQ i : ℝ) ≤ r) :
    (UpperScale.factor i : ℝ) / upPoly (UpperScale.weights i) r ≤ (scaleQ i : ℝ) := by
  have hr₀ : (0 : ℝ) ≤ radiusQ i := Rat.cast_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) (by positivity))
  have hm : upPoly (UpperScale.weights i) (radiusQ i) ≤ upPoly (UpperScale.weights i) r := by
    apply sum_le_sum
    intro t _
    gcongr
    · exact (UpperScale.weights i).w_nonneg _ _
    · exact (UpperScale.weights i).v_nonneg _ _
  have hi : (0 : ℝ) ≤ inverseQ i := Rat.cast_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) (by positivity))
  have hv : (1 : ℝ) ≤ (inverseQ i : ℝ) * (1 + (UpperScale.factor i : ℝ) *
      ((massQ i (radiusQ i) : ℝ) - 1)) := by exact_mod_cast (checked i).2.2.1
  rw [mass_cast, ← UpperScale.band_normalizer] at hv
  have hinv : 1 ≤ (inverseQ i : ℝ) * upPoly (UpperScale.weights i) r :=
    hv.trans (mul_le_mul_of_nonneg_left hm hi)
  have hh : (0 : ℝ) ≤ UpperScale.factor i := by exact_mod_cast (checked i).2.1
  have hp := one_pos.trans_le (one_le_upPoly (UpperScale.weights i) (hr₀.trans hr))
  rw [div_le_iff₀ hp, scaleQ, Rat.cast_mul, mul_assoc]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hinv hh

/-- Per-record prices can vary across physical blocks in a band. Only the sum of
changed coefficients in each state is used in the degree polynomial. -/
theorem block_le (i : Fin 310) (Cs Ca : UpIdx → ℝ) (hs : ∀ j, 0 ≤ Cs j) (ha : ∀ j, 0 ≤ Ca j)
    (hL : ∀ t, (∑ j ∈ changedOf t, Cs j) ≤ ((stateCap i t).1 : ℝ) ∧
      (∑ j ∈ changedOf t, Ca j) ≤ ((stateCap i t).2 : ℝ))
    {r : ℝ} (hr : (radiusQ i : ℝ) ≤ r) :
    let L := upperLedger (UpperScale.weights i) Cs Ca hs ha
    (∑ j, L.symCoef r j) / upPoly (UpperScale.weights i) r ≤
      polyEval (fun d => ((scaleQ i * symQ i d : ℚ) : ℝ)) r ∧
    (∑ j, L.skewCoef r j) / upPoly (UpperScale.weights i) r ≤
      polyEval (fun d => ((scaleQ i * skewQ i d : ℚ) : ℝ)) r := by
  dsimp only
  obtain ⟨h₁, h₂⟩ := (UpperScale.band_scaling i).normalized_comparison Cs Ca hs ha r
  let L := upperLedger (UpperRecords.bandWeights i) Cs Ca hs ha
  have hdeg := upperLedger_degreesInRange (UpperRecords.bandWeights i) Cs Ca hs ha
  rw [← UpperScale.band_normalizer] at h₁ h₂
  rw [h₁, h₂]
  have hr₀ : 0 ≤ r := le_trans (Rat.cast_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) (by positivity))) hr
  have hf := factor_le i hr
  have hscale : (0 : ℝ) ≤ scaleQ i := by exact_mod_cast scale_nonneg i
  have lift (c : ℕ → ℝ) (q : ℕ → ℚ) (p : ℝ) (hp : 0 ≤ p) (he : p = polyEval c r)
      (hc : ∀ d ∈ upperDegrees, c d ≤ (q d : ℝ)) :
      (UpperScale.factor i : ℝ) / upPoly (UpperScale.weights i) r * p ≤
        polyEval (fun d => ((scaleQ i * q d : ℚ) : ℝ)) r := by
    apply (mul_le_mul_of_nonneg_right hf hp).trans
    rw [he, polyEval, mul_sum]
    apply sum_le_sum
    intro d hd
    change _ ≤ ((scaleQ i * q d : ℚ) : ℝ) * r ^ d
    rw [Rat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc d hd) (pow_nonneg hr₀ _)) hscale
  constructor
  · apply lift L.coefS (symQ i) _ (sum_nonneg fun j _ => L.symCoef_nonneg hr₀ j)
      ((L.sum_symCoef r).trans (L.piRepS_add_piDel_eq hdeg r))
    exact fun d hd => coefS_le i Cs Ca hs ha (fun t => (hL t).1) hd
  · apply lift L.coefA (skewQ i) _ (sum_nonneg fun j _ => L.skewCoef_nonneg hr₀ j)
      ((L.sum_skewCoef r).trans (L.piRepA_eq_poly hdeg r))
    exact fun d _ => coefA_le i Cs Ca hs ha (fun t => (hL t).2) d

end Sarkozy.RecordInduction.UpperPrice
