module

public import Sarkozy.PrimeGram.SanityRef
public import Supplement.VerifiedLocalFold

/-! The translation-invariant part of the physical F21 operator. Averaging a
relative shift of the two triples kills both linear Paley channels. Of the
shifts, at most nine lead to a collision between the triples. -/

@[expose] public section

namespace Sarkozy.RecordInduction.VerifiedFold

open Finset Matrix Sarkozy.PrimeGram Sarkozy.SignedComponents Sarkozy.SignedEstimates
  Sarkozy.PartV Sarkozy.Labellings

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

local notation "qF" => (Fintype.card F : ℝ)

def ShiftInvariant (f : (Fin 3 → F) → ℝ) : Prop :=
  ∀ t x, f (trans t x) = f x

noncomputable def shiftAverage (K : (Fin 3 → F) → (Fin 3 → F) → ℝ)
    (x y : Fin 3 → F) : ℝ := (∑ t : F, K x (trans t y)) / qF

private theorem averaged_form (K : (Fin 3 → F) → (Fin 3 → F) → ℝ)
    (f g : (Fin 3 → F) → ℝ) (hg : ShiftInvariant g) :
    E2 (shiftAverage K) f g = E2 K f g := by
  have hq : qF ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold E2
  refine sum_congr rfl fun x _ => ?_
  let a (y : Fin 3 → F) := hfI x * hfI y * f x * g y / Hcard (F := F) ^ 2
  have ha (y : Fin 3 → F) (t : F) : a (trans t y) = a y := by
    have hy : hfI (trans t y) = hfI y := if_congr (HF_translate t y) rfl rfl
    simp only [a, hy, hg t y]
  calc ∑ y, hfI x * hfI y * f x * g y * shiftAverage K x y / Hcard (F := F) ^ 2 =
        (∑ y, ∑ t : F, a y * K x (trans t y)) / qF := by
          rw [sum_div]
          refine sum_congr rfl fun y _ => ?_
          rw [← mul_sum]
          unfold shiftAverage a
          ring
    _ = (∑ _t : F, ∑ y, a y * K x y) / qF := by
          rw [sum_comm]
          congr 1
          refine sum_congr rfl fun t _ => ?_
          exact Fintype.sum_equiv (trans t) _ _ (fun y => by rw [ha])
    _ = _ := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hq]
          exact sum_congr rfl fun y _ => by dsimp [a]; ring

private theorem average_leading (hR : ringChar F ≠ 2) (x y : Fin 3 → F) :
    shiftAverage (fun a b => chA a b + chB a b) x y = 0 := by
  have hχ : (∑ u : F, (quadraticChar F u : ℝ)) = 0 := by
    exact_mod_cast quadraticChar_sum_zero hR
  have hA : ∑ t : F, chA x (trans t y) = 0 := by
    rw [← hχ]
    exact Fintype.sum_equiv (Equiv.addLeft (y 2 - x 0)) _ _ (fun t => by
      simp only [chA, trans_apply, Equiv.coe_addLeft]; congr 2; ring)
  have hB : ∑ t : F, chB x (trans t y) = 0 := by
    rw [← hχ]
    exact Fintype.sum_equiv (Equiv.subLeft (x 2 - y 0)) _ _ (fun t => by
      simp only [chB, trans_apply, Equiv.subLeft_apply]; congr 2; ring)
  simp only [shiftAverage, sum_add_distrib, hA, hB, add_zero, zero_div]

private theorem average_collision (x y : Fin 3 → F) :
    |shiftAverage Crem x y| ≤ 36 / qF := by
  let bad := univ.image (fun ij : Fin 3 × Fin 3 => x ij.1 - y ij.2)
  have hcard : bad.card ≤ 9 := card_image_le.trans (by decide)
  have hbad (t : F) : Crem x (trans t y) ≤ if t ∈ bad then 4 else 0 := by
    by_cases ht : t ∈ bad
    · simpa only [ite_eq_left ht] using (Crem_bounds x (trans t y)).2
    · have hne : ∀ i j, x i ≠ trans t y j := by
        intro i j he
        apply ht
        refine mem_image.mpr ⟨(i,j), mem_univ _, ?_⟩
        change x i - y j = t
        rw [he, trans_apply]; abel
      rw [Crem, Icr, ite_eq_left hne, sub_self, zero_mul, ite_eq_right ht]
  have hs := sum_le_sum (fun t (_ : t ∈ univ) => hbad t)
  have he : (∑ t : F, if t ∈ bad then (4 : ℝ) else 0) = bad.card * 4 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  rw [he] at hs
  have hn := sum_nonneg (fun t (_ : t ∈ univ) => (Crem_bounds x (trans t y)).1)
  have hc : (bad.card : ℝ) ≤ 9 := by exact_mod_cast hcard
  rw [shiftAverage, abs_of_nonneg (div_nonneg hn (by positivity))]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private theorem form_of_pointwise {K : (Fin 3 → F) → (Fin 3 → F) → ℝ}
    {c : ℝ} (hK : ∀ x y, |K x y| ≤ c) (hc : 0 ≤ c) (hR : ringChar F ≠ 2)
    (h19 : 19 ≤ Fintype.card F) (f : (Fin 3 → F) → ℝ) :
    |E2 K f f| ≤ c * Enu (fun x => f x ^ 2) := by
  have hH := Hcard_pos (F := F) hR h19
  let a (x : Fin 3 → F) := hfI x * |f x| / Hcard (F := F)
  have h : |E2 K f f| ≤ c * (∑ x, a x) ^ 2 := by
    rw [sq, sum_mul, mul_sum]
    unfold E2
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [mul_sum, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_div, abs_of_pos (pow_pos hH 2), abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (hfI_nonneg' x), abs_of_nonneg (hfI_nonneg' y)]
    calc _ ≤ hfI x * hfI y * |f x| * |f y| * c / Hcard (F := F) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hK x y)
            (by positivity [hfI_nonneg' x, hfI_nonneg' y])) (sq_nonneg _)
      _ = _ := by dsimp [a]; ring
  exact h.trans (mul_le_mul_of_nonneg_left (sum_hf_abs_sq hR h19 f) hc)

theorem invariant_kernel_lower (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (h19 : 19 ≤ Fintype.card F) (f : (Fin 3 → F) → ℝ) (hf : ShiftInvariant f) :
    -(2 * qF⁻¹ / (1 - qF⁻¹) + 36 / qF) * Enu (fun x => f x ^ 2) ≤ E2 Psi0 f f := by
  have hab := abBound hR h3 h19 f f
  have hsq : 0 ≤ Enu (fun x => f x ^ 2) := sum_nonneg fun x _ =>
    div_nonneg (mul_nonneg (hfI_nonneg' x) (sq_nonneg _)) (Hcard_pos hR h19).le
  rw [Real.mul_self_sqrt hsq] at hab
  have hcol := form_of_pointwise average_collision (by positivity) hR h19 f
  rw [averaged_form _ f f hf] at hcol
  have hz := averaged_form (fun x y => chA x y + chB x y) f f hf
  rw [show shiftAverage (fun x y => chA x y + chB x y) = fun _ _ : Fin 3 → F => 0 from
    funext fun x => funext (average_leading hR x)] at hz
  simp only [E2, mul_zero, zero_div, sum_const_zero] at hz
  rw [E2_split]
  have hl := (abs_le.mp hab).1
  have hu := (abs_le.mp hcol).2
  change 0 = E2 (fun x y => chA x y + chB x y) f f at hz
  rw [← hz]; nlinarith [sq_nonneg (Enu f)]

end Sarkozy.RecordInduction.VerifiedFold
