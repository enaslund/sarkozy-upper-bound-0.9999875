module

public import Supplement.FourCycleSplit
import Mathlib.Tactic

/-! The split class arithmetic in Lemma `lem:dl:Phi`(ii) and the principal-series
case of Theorem `thm:dl:K`. -/

@[expose] public section

namespace Sarkozy.DLK

open Sarkozy.Characters Finset

variable {p : ℕ} [hp : Fact p.Prime]

/-- The cubic sum `Υ` in the split conjugacy class trace. -/
noncomputable def splitUpsilon (a : ZMod p) : ℂ :=
  ∑ t : ZMod p, chiC p (t * (a - t) * (a * t - 1))

theorem splitTorusSum_eq_sum_upsilon (μ : (ZMod p)ˣ →* ℂˣ) :
    splitTorusSum μ = ∑ a : (ZMod p)ˣ, (μ a : ℂ) * splitUpsilon (a : ZMod p) := rfl

private theorem quadratic_on_square {v : ZMod p} (hv : v ≠ 0) :
    chiC p (v ^ 2) = 1 := by
  change (((quadraticChar (ZMod p)) (v ^ 2) : ℤ) : ℂ) = 1
  rw [quadraticChar_sq_one' hv, Int.cast_one]

/-- Inversion of the split class parameter preserves its cubic trace. -/
theorem splitUpsilon_inv (a : (ZMod p)ˣ) : splitUpsilon (↑(a⁻¹) : ZMod p) = splitUpsilon (a : ZMod p) := by
  unfold splitUpsilon
  apply Finset.sum_congr rfl
  intro t _
  have e : t * ((↑(a⁻¹) : ZMod p) - t) * ((↑(a⁻¹) : ZMod p) * t - 1) =
      (↑(a⁻¹) : ZMod p) ^ 2 * (t * ((a : ZMod p) - t) * (a * t - 1)) := by
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring
  rw [e, map_mul, quadratic_on_square (a⁻¹).ne_zero, one_mul]

/-- The term removed at the identity in the split class sum. -/
theorem splitUpsilon_one (hp2 : p ≠ 2) : splitUpsilon (1 : ZMod p) = -chiC p (-1) := by
  have hχ : chiC p ≠ 1 := by
    apply (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int (Int.castRingHom ℂ))).mpr
    apply quadraticChar_ne_one
    rwa [ZMod.ringChar_zmod_n]
  have hsum : (∑ t : ZMod p, chiC p (-t)) = 0 := by
    have term (t : ZMod p) : chiC p (-t) = chiC p (-1) * chiC p t := by
      rw [← map_mul, neg_one_mul]
    rw [Finset.sum_congr rfl (fun t _ => term t), ← Finset.mul_sum, MulChar.sum_eq_zero_of_ne_one hχ, mul_zero]
  calc
    splitUpsilon (1 : ZMod p) =
        ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 1,
          chiC p (t * (1 - t) * (1 * t - 1)) := by
      rw [Finset.sum_erase_eq_sub (by simp)]
      simp [splitUpsilon, MulChar.map_zero]
    _ = ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 1, chiC p (-t) := by
      apply Finset.sum_congr rfl
      intro t ht
      have ht' : t - 1 ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase ht)
      have e : t * (1 - t) * (1 * t - 1) = (t - 1)^2 * (-t) := by ring
      rw [e, map_mul, quadratic_on_square ht', one_mul]
    _ = -chiC p (-1) := by rw [Finset.sum_erase_eq_sub (by simp), hsum, zero_sub]

/-- Conjugate principal-series parameters give the same split sum. -/
theorem splitTorusSum_inv (μ : (ZMod p)ˣ →* ℂˣ) : splitTorusSum μ⁻¹ = splitTorusSum μ := by
  simp only [splitTorusSum_eq_sum_upsilon]
  refine Fintype.sum_bijective Inv.inv (Equiv.inv _).bijective _ _ ?_
  intro a
  rw [splitUpsilon_inv, map_inv, MonoidHom.inv_apply]

/-- Removing the identity and the constant term in the split class sum. This also
applies to the quadratic character in the twisted Steinberg contribution. -/
theorem split_class_sum (hp2 : p ≠ 2) {μ : (ZMod p)ˣ →* ℂˣ} (hμ : μ ≠ 1) :
    (∑ a ∈ (Finset.univ : Finset (ZMod p)ˣ).erase 1, (μ a : ℂ) * (splitUpsilon (a : ZMod p) - 1)) =
      splitTorusSum μ + chiC p (-1) + 1 := by
  classical
  let φ : (ZMod p)ˣ →* ℂ := (Units.coeHom ℂ).comp μ
  have hφ : φ ≠ 1 := by
    intro h
    apply hμ
    ext a
    exact DFunLike.congr_fun h a
  have hsum : (∑ a : (ZMod p)ˣ, (μ a : ℂ)) = 0 := by
    simpa [hφ, φ] using sum_hom_units φ
  rw [Finset.sum_erase_eq_sub (by simp)]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum, sub_zero, map_one,
    Units.val_one, one_mul, splitUpsilon_one hp2, ← splitTorusSum_eq_sum_upsilon]
  ring

/-- The normalized class-sum expression in the principal-series paragraph of
`thm:dl:K` equals `S(μ)`. This is the arithmetic consequence of the class trace formula. -/
theorem split_principal_class_sum (hp2 : p ≠ 2) {μ : (ZMod p)ˣ →* ℂˣ} (hμ : μ ≠ 1) :
    -(1 + chiC p (-1)) + (1/2 : ℂ) *
      ∑ a ∈ (Finset.univ : Finset (ZMod p)ˣ).erase 1,
        ((μ a : ℂ) + (μ⁻¹ a : ℂ)) * (splitUpsilon (a : ZMod p) - 1) = splitTorusSum μ := by
  simp only [add_mul, Finset.sum_add_distrib]
  rw [split_class_sum hp2 hμ, split_class_sum hp2 ((inv_ne_one (a := μ)).mpr hμ), splitTorusSum_inv]
  ring

/-- Bound for the concrete normalized principal-series class sum. -/
theorem norm_split_principal_class_sum_le (hp2 : p ≠ 2) {μ : (ZMod p)ˣ →* ℂˣ} (hμ : μ ≠ 1) :
    ‖-(1 + chiC p (-1)) + (1/2 : ℂ) *
      ∑ a ∈ (Finset.univ : Finset (ZMod p)ˣ).erase 1,
        ((μ a : ℂ) + (μ⁻¹ a : ℂ)) * (splitUpsilon (a : ZMod p) - 1)‖ ≤ 2 * p := by
  rw [split_principal_class_sum hp2 hμ]
  exact norm_splitTorusSum_le hp2 μ

end Sarkozy.DLK
