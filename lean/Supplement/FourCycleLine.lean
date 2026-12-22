module

public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-!
# The line sum for the nonsplit torus in Section 15

For a finite quadratic field extension, a multiplicative character nontrivial on
the base units has modulus exactly the square root of the base field size on
every affine line outside the base field, summed in the base-field direction.
-/

@[expose] public section

open Finset
open scoped ComplexConjugate

namespace Sarkozy.DLK

section
variable {F K : Type*} [Field F] [Field K] [Algebra F K]

private theorem independent_coeff {w : K} (hw : w ∉ Set.range (algebraMap F K))
    {a b : F} (h : algebraMap F K a = w * algebraMap F K b) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst b
    simpa using h
  have hb' : algebraMap F K b ≠ 0 := (map_ne_zero _).mpr hb
  exfalso
  apply hw
  refine ⟨a / b, ?_⟩
  rw [map_div₀, div_eq_iff hb', h]

private theorem line_ne {α : K} (hα : α ∉ Set.range (algebraMap F K)) (a : F) :
    algebraMap F K a + α ≠ 0 := by
  intro he
  apply hα
  exact ⟨-a, by rw [map_neg]; linear_combination -he⟩

private theorem ratio_outside {α : K} (hα : α ∉ Set.range (algebraMap F K))
    {a b : F} (hab : a ≠ b) :
    (algebraMap F K a + α) / (algebraMap F K b + α) ∉ Set.range (algebraMap F K) := by
  rintro ⟨c, hc⟩
  have h := (div_eq_iff (line_ne hα b)).mp hc.symm
  have e : algebraMap F K (c*b-a) = α * algebraMap F K (1-c) := by
    rw [map_sub, map_mul, map_sub, map_one]
    linear_combination -h
  obtain ⟨h₁,h₂⟩ := independent_coeff hα e
  have hc1 : c = 1 := (sub_eq_zero.mp h₂).symm
  exact hab (by simpa [hc1, eq_comm] using (sub_eq_zero.mp h₁).symm)

private theorem ratio_injective {α : K} (hα : α ∉ Set.range (algebraMap F K))
    {a b c d : F} (hab : a ≠ b)
    (he : (algebraMap F K a + α) / (algebraMap F K b + α) =
      (algebraMap F K c + α) / (algebraMap F K d + α)) : a = c ∧ b = d := by
  let w := (algebraMap F K a + α) / (algebraMap F K b + α)
  have e₁ : w * (algebraMap F K b + α) = algebraMap F K a + α := div_mul_cancel₀ _ (line_ne hα b)
  have e₂ : w * (algebraMap F K d + α) = algebraMap F K c + α :=
    ((div_eq_iff (line_ne hα d)).mp he.symm).symm
  have e : algebraMap F K (a - c) = w * algebraMap F K (b - d) := by
    simp only [map_sub]
    linear_combination e₂ - e₁
  obtain ⟨h₁,h₂⟩ := independent_coeff (ratio_outside hα hab) e
  exact ⟨sub_eq_zero.mp h₁, sub_eq_zero.mp h₂⟩

variable [Fintype F] [Fintype K]

/-- Completing the ratio map by sending diagonal pairs to the base field
gives a bijection onto the entire quadratic extension. -/
theorem lineRatio_bijective [DecidableEq F] (h₂ : Module.finrank F K = 2)
    {α : K} (hα : α ∉ Set.range (algebraMap F K)) :
    Function.Bijective (fun z : F × F => if z.1 = z.2 then algebraMap F K z.1 else
      (algebraMap F K z.1 + α) / (algebraMap F K z.2 + α)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ he
    dsimp only at he
    split_ifs at he with hab hcd hcd
    · have hac := (algebraMap F K).injective he
      exact Prod.ext hac (hab.symm.trans (hac.trans hcd))
    · exact (ratio_outside hα hcd ⟨a, he⟩).elim
    · exact (ratio_outside hα hab ⟨c, he.symm⟩).elim
    · exact Prod.ext (ratio_injective hα hab he).1 (ratio_injective hα hab he).2
  · rw [Fintype.card_prod, Module.card_eq_pow_finrank (K := F) (V := K), h₂, pow_two]

/-- The exact line-sum modulus used to bound the nonsplit torus character sums.
A unit witnessing nontriviality on the base field also witnesses nontriviality
of the character on the extension. -/
theorem quadraticExtension_line_sum (χ : MulChar K ℂ) (h₂ : Module.finrank F K = 2)
    (hu : ∃ u : Fˣ, χ (algebraMap F K (u : F)) ≠ 1)
    {α : K} (hα : α ∉ Set.range (algebraMap F K)) :
    ‖∑ m : F, χ (algebraMap F K m + α)‖ = Real.sqrt (Fintype.card F) := by
  classical
  obtain ⟨u, hu⟩ := hu
  have hK : ∑ w : K, χ w = 0 := by
    apply MulChar.sum_eq_zero_of_ne_one
    intro h
    apply hu
    rw [h, MulChar.one_apply (u.isUnit.map (algebraMap F K))]
  have hF : ∑ m : F, χ (algebraMap F K m) = 0 := by
    have h := (mulLeft_bijective₀ (u : F) u.ne_zero).sum_comp (fun a => χ (algebraMap F K a))
    simp only [map_mul, ← mul_sum] at h
    exact (mul_eq_zero.mp (show (χ (algebraMap F K (u : F)) - 1) *
      (∑ m : F, χ (algebraMap F K m)) = 0 by linear_combination h)).resolve_left (sub_ne_zero.mpr hu)
  let L (a : F) : K := algebraMap F K a + α
  let W (a b : F) : K := if a = b then algebraMap F K a else L a / L b
  have hW : ∑ a, ∑ b, χ (W a b) = 0 := by
    rw [← Fintype.sum_prod_type' (fun a b => χ (W a b))]
    exact ((lineRatio_bijective h₂ hα).sum_comp χ).trans hK
  have hpoint (a b : F) : χ (L a) * conj (χ (L b)) =
      χ (W a b) + (if b = a then 1 - χ (algebraMap F K a) else 0) := by
    rw [← Complex.star_def, MulChar.star_apply', MulChar.inv_apply_eq_inv']
    have hdiv : χ (L a / L b) = χ (L a) / χ (L b) := by
      symm
      apply (div_eq_iff ((isUnit_iff_ne_zero.mpr (line_ne hα b)).map χ).ne_zero).mpr
      rw [← map_mul, div_mul_cancel₀ _ (line_ne hα b)]
    rw [← div_eq_mul_inv, ← hdiv]
    by_cases he : a = b
    · subst b
      rw [div_self (line_ne hα a), map_one]
      simp [W]
    · simp [W, he, Ne.symm he]
  let z := ∑ a, χ (L a)
  have hz : z * conj z = (Fintype.card F : ℂ) := by
    dsimp [z]
    simp only [map_sum, sum_mul, mul_sum, hpoint, sum_add_distrib]
    simp [sum_sub_distrib, hF]
    rwa [sum_comm]
  have hs : ‖z‖ ^ 2 = (Fintype.card F : ℝ) := by
    rw [Complex.mul_conj'] at hz
    exact_mod_cast hz
  have hn := Real.sqrt_sq (norm_nonneg z)
  rwa [hs, eq_comm] at hn

end
end Sarkozy.DLK
