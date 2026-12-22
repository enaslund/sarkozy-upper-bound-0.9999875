module

public import Supplement.WeilOddDegree
public import Sarkozy.SpectralD.WeilStars
public import Sarkozy.SecondOrder.MovingRoot

/-! Untwisted products of moving-root traces reduce to ordinary root sums
by the exact two-point orthogonality relation for the quadratic character. -/

@[expose] public section

namespace Sarkozy.Target.MovingTrace

open Finset Sarkozy.SecondOrder
open scoped symmDiff

variable {p : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p

noncomputable def kernel (y x : K) : ℝ := (quadraticChar K (y-x) : ℝ)
noncomputable def raw (f : K → ℝ) (x : K) : ℝ := ∑ y, f y * kernel y x
def parity (S : Finset K) : ℝ := if Odd S.card then 1 else 0

theorem tau_raw (S : Finset K) (x : K) :
    tau p S x = (raw (chiA p S) x + parity S) / p := by
  simp only [tau, raw, kernel, parity, chiA, map_mul, Int.cast_sum, Int.cast_mul]
  ring

theorem raw_sum (hp2 : p ≠ 2) (f : K → ℝ) : ∑ x, raw f x = 0 := by
  unfold raw
  rw [sum_comm]
  simp only [← mul_sum, kernel, sum_chi_sub_left hp2, mul_zero, sum_const_zero]

theorem raw_gram (hp2 : p ≠ 2) (f g : K → ℝ) :
    ∑ x, raw f x * raw g x = p * ∑ y, f y * g y - (∑ y, f y) * (∑ y, g y) := by
  have expand (x : K) : raw f x * raw g x =
      ∑ y, ∑ z, f y * g z * (kernel y x * kernel z x) := by
    unfold raw
    rw [sum_mul_sum]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
  simp_rw [expand]
  rw [sum_comm]
  have sumx (y : K) : ∑ x, ∑ z, f y * g z * (kernel y x * kernel z x) =
      ∑ z, ((p : ℝ) * (if y = z then f y * g z else 0) - f y * g z) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [← mul_sum, show ∑ x, kernel y x * kernel z x = _ from sum_chi_mul_chi hp2 y z]
    split_ifs <;> ring
  simp_rw [sumx, sum_sub_distrib, ← mul_sum]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte, ← sum_mul]

theorem tau_covariance (hp2 : p ≠ 2) (S T : Finset K) :
    (1 / (p : ℝ)) * ∑ x, tau p S x * tau p T x =
      ((p : ℝ) * ∑ y, chiA p S y * chiA p T y - (∑ y, chiA p S y) * (∑ y, chiA p T y) +
        p * parity S * parity T) / (p:ℝ)^3 := by
  have expand (x : K) : tau p S x * tau p T x =
      ((raw (chiA p S) x * raw (chiA p T) x + raw (chiA p S) x * parity T) +
        parity S * raw (chiA p T) x + parity S * parity T) / (p:ℝ)^2 := by
    rw [tau_raw, tau_raw]
    ring
  simp_rw [expand]
  rw [← sum_div, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum,
      raw_sum hp2, raw_sum hp2, raw_gram hp2]
  simp [ZMod.card, nsmul_eq_mul]
  ring

theorem chiA_product (S T : Finset K) (x : K) :
    chiA p S x * chiA p T x = chiA p (S ∆ T) x -
      (if x ∈ S ∩ T then chiA p (S ∆ T) x else 0) := by
  have h (B : Finset K) : chiA p B x = ∏ b ∈ B, SpectralC.chiRe (x-b) := by
    simp [chiA, map_prod, SpectralC.chiRe]
  rw [h, h, SpectralD.prod_mul_prod_eq, show (∏ b ∈ S ∩ T, SpectralC.chiRe (x-b))^2 =
    (if x ∈ (S ∩ T).image id then (0:ℝ) else 1) from SpectralC.prod_chiRe_sq _ id x,
    image_id, h]
  split_ifs <;> ring

theorem overlap_bound (hW : Weil) (hp2 : p ≠ 2) (S T : Finset K) (hS : 2 ≤ S.card) :
    |(∑ x, chiA p S x * chiA p T x) - (if S = T then (p:ℝ) else 0)| ≤
      ((S.card : ℝ) + T.card - 1) * Real.sqrt p + (S.card + T.card) := by
  classical
  have e := sum_congr (s₁ := (univ : Finset K)) rfl (fun x _ => chiA_product S T x)
  rw [sum_sub_distrib, sum_ite_mem, univ_inter] at e
  have herr : |∑ x ∈ S ∩ T, chiA p (S ∆ T) x| ≤ (S.card : ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc _ ≤ ∑ _ ∈ S ∩ T, (1:ℝ) := sum_le_sum fun x _ => abs_chiA_le_one _ _
         _ ≤ (S.card:ℝ) := by simpa using (Finset.card_le_card inter_subset_left : (S ∩ T).card ≤ S.card)
  have hs : (2:ℝ) ≤ S.card := by exact_mod_cast hS
  by_cases he : S = T
  · subst T
    have hempty (x : K) : chiA p ∅ x = 1 := by simp [chiA]
    simp only [symmDiff_self, bot_eq_empty, inter_self, hempty, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at e
    rw [ite_eq_left rfl]
    have hm : (∑ x, chiA p S x * chiA p S x) - (p:ℝ) = -(S.card:ℝ) := by
      linarith
    rw [hm, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    nlinarith [mul_nonneg (show 0 ≤ (S.card:ℝ)+S.card-1 by linarith) (Real.sqrt_nonneg p)]
  · rw [ite_eq_right he, sub_zero, e]
    have hw := hW p hp2 (S ∆ T) (symmDiff_nonempty.mpr he)
    have hc : ((S ∆ T).card:ℝ) ≤ (S.card:ℝ) + T.card := by
      exact_mod_cast (card_le_card symmDiff_subset_union).trans (card_union_le S T)
    have hsum : |∑ x, chiA p (S ∆ T) x| ≤ (((S ∆ T).card:ℝ)-1) * Real.sqrt p := by
      simpa [chiA] using hw
    apply (abs_sub _ _).trans
    linarith [mul_le_mul_of_nonneg_right (sub_le_sub_right hc 1) (Real.sqrt_nonneg (p:ℝ)),
      Nat.cast_nonneg (α := ℝ) T.card]

end Sarkozy.Target.MovingTrace
