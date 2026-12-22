module

public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! The square-character filter in Lemma `lem:dl:split`(a). -/

@[expose] public section

namespace Sarkozy.DLK

open Finset

variable {G : Type*} [CommGroup G] [Fintype G]

private theorem torus_char_sum [DecidableEq (G →* ℂˣ)] (ψ : G →* ℂˣ) :
    ∑ x : G, (ψ x : ℂ) = if ψ = 1 then (Fintype.card G : ℂ) else 0 := by
  classical
  split_ifs with h
  · simp [h]
  · obtain ⟨g, hg⟩ : ∃ g, ψ g ≠ 1 := by
      by_contra! hh
      exact h (MonoidHom.ext hh)
    apply eq_zero_of_mul_eq_self_left (show (ψ g : ℂ) ≠ 1 from fun e => hg (Units.ext e))
    simp only [Finset.mul_sum, ← Units.val_mul, ← map_mul]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective g) _ _ fun _ => rfl

variable [Fintype (G →* ℂˣ)] [DecidableEq (G →* ℂˣ)]

omit [DecidableEq (G →* ℂˣ)] in
private theorem torus_dual_sum [DecidableEq G] (x : G) :
    ∑ κ : G →* ℂˣ, (κ x : ℂ) = if x = 1 then (Fintype.card G : ℂ) else 0 := by
  classical
  by_cases hx : x = 1
  · have hc := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ
    simp only [Nat.card_eq_fintype_card] at hc
    simp [hx, hc]
  · obtain ⟨κ, hκ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hx
    let e : (G →* ℂˣ) →* ℂˣ := MonoidHom.eval x
    have he : e ≠ 1 := fun h => hκ (DFunLike.congr_fun h κ)
    simpa [hx, he, e] using torus_char_sum e

omit [DecidableEq (G →* ℂˣ)] in
private theorem torus_inversion (f : G → ℂ) (v : G) :
    ∑ κ : G →* ℂˣ, (∑ w : G, (κ w : ℂ) * f w) * (κ v : ℂ)⁻¹ =
      (Fintype.card G : ℂ) * f v := by
  classical
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have term (w : G) (κ : G →* ℂˣ) :
      (κ w : ℂ) * f w * (κ v : ℂ)⁻¹ = (κ (w / v) : ℂ) * f w := by
    simp [div_eq_mul_inv, mul_right_comm]
  simp_rw [term, ← Finset.sum_mul, torus_dual_sum, div_eq_one, ite_mul, zero_mul]
  simp

/-- Fourier inversion for the square map. Every root occurs once, and the formula
also covers characters without square roots. -/
theorem torus_square_filter (ψ : G →* ℂˣ) (f : G → ℂ) :
    (∑ y : G, (ψ y : ℂ) * f (y ^ 2)) =
      ∑ κ ∈ Finset.univ.filter (fun κ : G →* ℂˣ => κ ^ 2 = ψ),
        ∑ w : G, (κ w : ℂ) * f w := by
  classical
  apply mul_left_cancel₀ (show (Fintype.card G : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let A (κ : G →* ℂˣ) := ∑ w : G, (κ w : ℂ) * f w
  calc
    _ = ∑ y : G, ∑ κ : G →* ℂˣ, A κ * ((ψ / κ ^ 2) y : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [mul_left_comm, ← torus_inversion f (y ^ 2), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro κ _
      simp [A, div_eq_mul_inv, mul_assoc, mul_comm]
    _ = ∑ κ : G →* ℂˣ, A κ * (if κ ^ 2 = ψ then (Fintype.card G : ℂ) else 0) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, torus_char_sum]
      apply Finset.sum_congr rfl
      intro κ _
      have e : ψ / κ ^ 2 = 1 ↔ κ ^ 2 = ψ :=
        (div_eq_one (a := ψ) (b := κ ^ 2)).trans eq_comm
      by_cases h : κ ^ 2 = ψ
      · rw [ite_eq_left (e.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun a => h (e.mp a)), ite_eq_right h]
    _ = _ := by
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro κ _
      split_ifs <;> simp [A, mul_comm]

/-- A cyclic torus has at most two square roots of a given character. -/
theorem torus_square_roots_card_le_two [IsCyclic G] (ψ : G →* ℂˣ) :
    (Finset.univ.filter (fun κ : G →* ℂˣ => κ ^ 2 = ψ)).card ≤ 2 := by
  classical
  let e := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ).some
  let : IsCyclic (G →* ℂˣ) := isCyclic_of_surjective e.symm e.symm.surjective
  by_cases h : ∃ κ : G →* ℂˣ, κ ^ 2 = ψ
  · obtain ⟨κ₀, hκ₀⟩ := h
    refine le_trans ?_ (IsCyclic.card_pow_eq_one_le (α := G →* ℂˣ) (n := 2) (by decide))
    apply Finset.card_le_card_of_injOn (fun κ : G →* ℂˣ => κ / κ₀)
    · intro κ hκ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hκ ⊢
      calc
        _ = κ ^ 2 / κ₀ ^ 2 := div_pow κ κ₀ 2
        _ = 1 := by rw [hκ, hκ₀]; exact div_self' ψ
    · exact fun _ _ _ _ h' => (div_left_inj).mp h'
  · have hempty : (Finset.univ.filter (fun κ : G →* ℂˣ => κ ^ 2 = ψ)) = ∅ := by
      ext κ
      simpa using (not_exists.mp h κ)
    simp [hempty]

/-- Testing the square filter at the identity counts its character roots. In an even
cyclic group the answer is exactly two or zero according to the value at its
nonidentity involution. -/
theorem torus_square_roots_card [IsCyclic G] (ψ : G →* ℂˣ)
    {z : G} (hz : z ≠ 1) (hz₂ : z ^ 2 = 1) :
    ((Finset.univ.filter (fun κ : G →* ℂˣ => κ ^ 2 = ψ)).card : ℂ) =
      1 + (ψ z : ℂ) := by
  classical
  have pair : Finset.univ.filter (fun y : G => y ^ 2 = 1) = {z, 1} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp [*]
    · simpa [hz] using (IsCyclic.card_pow_eq_one_le (α := G) (n := 2) (by decide))
  have filter := torus_square_filter ψ (fun w => if w = 1 then 1 else 0)
  have lhs : (∑ y : G, (ψ y : ℂ) * (if y ^ 2 = 1 then 1 else 0)) =
      ∑ y ∈ Finset.univ.filter (fun y : G => y ^ 2 = 1), (ψ y : ℂ) := by
    simp [Finset.sum_filter, mul_ite]
  rw [lhs, pair] at filter
  simpa [mul_ite, hz, add_comm] using filter.symm

/-- An odd character pairs to zero against every function of the square. -/
theorem torus_square_sum_odd (ψ : G →* ℂˣ) (f : G → ℂ) {z : G}
    (hz₂ : z ^ 2 = 1) (hψ : (ψ z : ℂ) = -1) :
    (∑ y : G, (ψ y : ℂ) * f (y ^ 2)) = 0 := by
  classical
  rw [torus_square_filter]
  have empty : Finset.univ.filter (fun κ : G →* ℂˣ => κ ^ 2 = ψ) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro κ hκ
    have h := (Finset.mem_filter.mp hκ).2
    have e : (ψ z : ℂ) = 1 := by
      rw [← h, MonoidHom.pow_apply, ← map_pow, hz₂, map_one, Units.val_one]
    have impossible := e.symm.trans hψ
    norm_num at impossible
  simp [empty]

end Sarkozy.DLK
