module

public import Supplement.FourCycleTorus
public import Sarkozy.Characters.GaussJacobi
import Mathlib.Tactic

/-! The split-torus sum of Lemma `lem:dl:split`(b), from its defining cubic down
to its two Jacobi factors. -/

@[expose] public section

namespace Sarkozy.DLK

open Sarkozy.Characters
open Finset
open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime]


/-- The split sum `S(μ)` with the full field sum defining `Υ(a)`. -/
noncomputable def splitTorusSum (μ : (ZMod p)ˣ →* ℂˣ) : ℂ :=
  ∑ a : (ZMod p)ˣ, (μ a : ℂ) *
    ∑ t : ZMod p, chiC p (t * (a - t) * (a * t - 1))

private theorem sum_field_eq_sum_units {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : F → ℂ) (h0 : f 0 = 0) : (∑ t : F, f t) = ∑ t : Fˣ, f t := by
  classical
  rw [Fintype.sum_eq_add_sum_subtype_ne f 0, h0, zero_add]
  exact (unitsEquivNeZero.sum_comp (fun t => f t.val)).symm

private theorem split_change (μ : (ZMod p)ˣ →* ℂˣ) :
    splitTorusSum μ =
      ∑ c : (ZMod p)ˣ, (μ c : ℂ) * chiC p (c - 1) *
        ∑ t : (ZMod p)ˣ, (μ⁻¹ t : ℂ) * chiC p (c - (t : ZMod p) ^ 2) := by
  classical
  unfold splitTorusSum
  have nonzero_terms (a : (ZMod p)ˣ) :
      (∑ t : ZMod p, chiC p (t * (a - t) * (a * t - 1))) =
        ∑ t : (ZMod p)ˣ, chiC p ((t : ZMod p) * (a - t) * (a * t - 1)) :=
    sum_field_eq_sum_units (F := ZMod p) (fun t => chiC p (t * (a - t) * (a * t - 1))) (by simp [MulChar.map_zero])
  simp_rw [nonzero_terms, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset (ZMod p)ˣ))
    (f := fun c t => (μ c : ℂ) * chiC p (c - 1) *
      ((μ⁻¹ t : ℂ) * chiC p (c - (t : ZMod p)^2)))]
  apply Finset.sum_congr rfl
  intro t _
  refine Fintype.sum_bijective (fun a => a * t) (Group.mulRight_bijective t) _ _ ?_
  intro a
  have e : (t : ZMod p) * (a - t) * (a * t - 1) =
      ((a : ZMod p) * t - 1) * (a * t - (t : ZMod p)^2) := by ring
  rw [e, map_mul]
  simp only [Units.val_mul, map_mul, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  field_simp

private theorem scaled_jacobi (κ : (ZMod p)ˣ →* ℂˣ) (c : (ZMod p)ˣ) :
    (∑ y : (ZMod p)ˣ, (κ y : ℂ) * chiC p (c - (y : ZMod p))) =
      ((κ c : ℂ) * chiC p c) * jacobiSum (MulChar.ofUnitHom κ) (chiC p) := by
  rw [jacobiSum, sum_field_eq_sum_units (F := ZMod p)
    (fun t => MulChar.ofUnitHom κ t * chiC p (1 - t)) (by simp [MulChar.map_zero]), Finset.mul_sum]
  refine Fintype.sum_bijective (fun v => c⁻¹ * v) (Group.mulLeft_bijective c⁻¹) _ _ ?_
  intro y
  have e : (c : ZMod p) - y = (c : ZMod p) * (1 - (↑(c⁻¹ * y) : ZMod p)) := by
    rw [mul_sub, mul_one, ← Units.val_mul, mul_inv_cancel_left]
  have hcancel : (κ c : ℂ) * (κ (c⁻¹ * y) : ℂ) = (κ y : ℂ) := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left]
  rw [e, map_mul, MulChar.ofUnitHom_coe]
  linear_combination (norm := ring) -(chiC p c * chiC p (1 - (↑(c⁻¹ * y) : ZMod p))) * hcancel

/-- Exact Fourier factorization of the paper's split cubic into its two Jacobi sums. -/
theorem splitTorusSum_jacobi [Fintype ((ZMod p)ˣ →* ℂˣ)] (μ : (ZMod p)ˣ →* ℂˣ) :
    splitTorusSum μ = chiC p (-1) *
      ∑ κ ∈ Finset.univ.filter (fun κ : (ZMod p)ˣ →* ℂˣ => κ ^ 2 = μ⁻¹),
        jacobiSum (MulChar.ofUnitHom κ) (chiC p) *
          jacobiSum (MulChar.ofUnitHom κ⁻¹ * chiC p) (chiC p) := by
  classical
  rw [split_change]
  have transform (c : (ZMod p)ˣ) :=
    torus_square_filter μ⁻¹ (fun y : (ZMod p)ˣ => chiC p (c - (y : ZMod p)))
  simp only [Units.val_pow_eq_pow_val] at transform
  simp_rw [transform, scaled_jacobi, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro κ hκ
  have hroot := (Finset.mem_filter.mp hκ).2
  change _ = chiC p (-1) * (jacobiSum _ _ * ∑ t : ZMod p,
    (MulChar.ofUnitHom κ⁻¹ * chiC p) t * chiC p (1 - t))
  rw [sum_field_eq_sum_units (F := ZMod p)
    (fun t => (MulChar.ofUnitHom κ⁻¹ * chiC p) t * chiC p (1 - t)) (by simp [MulChar.map_zero]),
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  have hcancel : (μ c : ℂ) * (κ c : ℂ) = (κ c : ℂ)⁻¹ := by
    have he := congrArg (fun h : (ZMod p)ˣ →* ℂˣ => ((h c : ℂˣ) : ℂ)) hroot
    simp only [MonoidHom.pow_apply, MonoidHom.inv_apply, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val] at he
    have hμ : (μ c : ℂ) = ((κ c : ℂ)^2)⁻¹ := by rw [he, inv_inv]
    rw [hμ, sq, mul_inv]
    simp
  have eneg : (c : ZMod p) - 1 = (-1) * (1 - (c : ZMod p)) := by ring
  rw [eneg, map_mul]
  simp only [MulChar.mul_apply, MulChar.ofUnitHom_coe, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  linear_combination (norm := ring) chiC p (-1) * chiC p (1 - c) * chiC p c *
    jacobiSum (MulChar.ofUnitHom κ) (chiC p) * hcancel

/-- An odd split character gives zero exactly. -/
theorem splitTorusSum_eq_zero_of_odd (μ : (ZMod p)ˣ →* ℂˣ)
    (hμ : (μ (-1) : ℂ) = -1) : splitTorusSum μ = 0 := by
  let : Fintype ((ZMod p)ˣ →* ℂˣ) := Fintype.ofFinite _
  rw [split_change]
  apply Finset.sum_eq_zero
  intro c _
  have hneg : ((μ⁻¹) (-1) : ℂ) = -1 := by simp [hμ]
  have hz := torus_square_sum_odd μ⁻¹
    (fun y : (ZMod p)ˣ => chiC p (c - (y : ZMod p))) (z := -1) (by simp) hneg
  simp only [Units.val_pow_eq_pow_val] at hz
  rw [hz, mul_zero]

/-- The character roots in the Jacobi expansion are exactly two for an even split mode. -/
theorem split_square_roots_card_of_even [Fintype ((ZMod p)ˣ →* ℂˣ)] (hp2 : p ≠ 2)
    (μ : (ZMod p)ˣ →* ℂˣ) (hμ : (μ (-1) : ℂ) = 1) :
    (Finset.univ.filter (fun κ : (ZMod p)ˣ →* ℂˣ => κ ^ 2 = μ⁻¹)).card = 2 := by
  let : Fact (2 < p) := ⟨lt_of_le_of_ne hp.out.two_le hp2.symm⟩
  have hz : (-1 : (ZMod p)ˣ) ≠ 1 := fun h => ZMod.neg_one_ne_one (congrArg Units.val h)
  have h := torus_square_roots_card μ⁻¹ hz (by simp)
  simp [hμ] at h
  exact_mod_cast h

private theorem norm_char_neg_one (ρ : MulChar (ZMod p) ℂ) : ‖ρ (-1)‖ = 1 := by
  have he : ‖ρ (-1)‖ ^ 2 = 1 := by
    rw [← norm_pow, ← map_pow]; simp
  nlinarith [norm_nonneg (ρ (-1))]

private theorem jacobi_norm_le (hp2 : p ≠ 2) (ρ : MulChar (ZMod p) ℂ) :
    ‖jacobiSum ρ (chiC p)‖ ≤ Real.sqrt p := by
  have hχ : chiC p ≠ 1 := by
    apply (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int (Int.castRingHom ℂ))).mpr
    apply quadraticChar_ne_one
    rwa [ZMod.ringChar_zmod_n]
  have hbound : 1 ≤ Real.sqrt p := by
    exact Real.one_le_sqrt.mpr (by exact_mod_cast hp.out.one_le)
  by_cases hρ : ρ = 1
  · simpa [hρ, jacobiSum_one_nontrivial hχ] using hbound
  by_cases htriv : ρ * chiC p = 1
  · have h : chiC p = ρ⁻¹ := (eq_inv_of_mul_eq_one_right htriv)
    rw [h, jacobiSum_nontrivial_inv hρ, norm_neg, norm_char_neg_one]
    exact hbound
  exact (norm_jacobiSum hρ hχ htriv).le

/-- For every split mode at an odd prime, the two Jacobi factors give `|S(μ)| ≤ 2p`. -/
theorem norm_splitTorusSum_le (hp2 : p ≠ 2) (μ : (ZMod p)ˣ →* ℂˣ) :
    ‖splitTorusSum μ‖ ≤ 2 * p := by
  let : Fintype ((ZMod p)ˣ →* ℂˣ) := Fintype.ofFinite _
  rw [splitTorusSum_jacobi, norm_mul, norm_char_neg_one, one_mul]
  let roots := Finset.univ.filter (fun κ : (ZMod p)ˣ →* ℂˣ => κ ^ 2 = μ⁻¹)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _κ ∈ roots, (p : ℝ) := by
      apply Finset.sum_le_sum
      intro κ _
      rw [norm_mul, ← Real.mul_self_sqrt (show (0 : ℝ) ≤ p by positivity)]
      exact mul_le_mul (jacobi_norm_le hp2 _) (jacobi_norm_le hp2 _) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = (roots.card : ℝ) * p := by simp
    _ ≤ 2 * p := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast torus_square_roots_card_le_two μ⁻¹

end Sarkozy.DLK
