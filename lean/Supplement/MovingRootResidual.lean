module

public import Supplement.MovingRootOrthogonality

/-! The remaining moving-root estimates involve a nonempty quadratic twist
for second moments and at least two twisting roots for first moments. -/

@[expose] public section

namespace Sarkozy.Target.MovingTrace

open Finset Sarkozy.SecondOrder

variable {p : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p

def First (S A : Finset K) : Prop :=
  let r := 1 / Real.sqrt p
  |(1 / (p : ℝ)) * ∑ x, chiA p A x * tau p S x| ≤
    r^2 * (((S.card : ℝ) + A.card - 1) * gam S.card + r * (S.card + A.card) * S.card)

def Second (S T A : Finset K) : Prop :=
  let r := 1 / Real.sqrt p
  |(1 / (p : ℝ)) * (∑ x, chiA p A x * tau p S x * tau p T x) -
      (if S = T ∧ A = ∅ then 1 / (p:ℝ) else 0)| ≤
    r^3 * (((S.card:ℝ) + T.card + A.card - 1) * gam S.card * gam T.card + 1 +
      r * (S.card + T.card + A.card) * S.card * T.card)

private theorem gam_ge (n : ℕ) (hn : 2 ≤ n) : (2:ℝ) ≤ gam n := by
  exact_mod_cast (show 2 ≤ 2*(n/2) by omega)

theorem second_empty (hW : Weil) (hp2 : p ≠ 2) (S T : Finset K) (hS : 2 ≤ S.card)
    (hT : 2 ≤ T.card) : Second S T ∅ := by
  let q := Real.sqrt (p:ℝ)
  let s : ℝ := S.card
  let t : ℝ := T.card
  let u : ℝ := ∑ x, chiA p S x
  let v : ℝ := ∑ x, chiA p T x
  let d : ℝ := (∑ x, chiA p S x * chiA p T x) - (if S = T then (p:ℝ) else 0)
  let c := parity S
  let e := parity T
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hq : 0 < q := Real.sqrt_pos.mpr hp0
  have hq2 : (p:ℝ) = q^2 := (Real.sq_sqrt hp0.le).symm
  have hs : 2 ≤ s := by dsimp [s]; exact_mod_cast hS
  have ht : 2 ≤ t := by dsimp [t]; exact_mod_cast hT
  have hd : |d| ≤ (s+t-1)*q + (s+t) := overlap_bound hW hp2 S T hS
  have hw (B : Finset K) (hb : B.Nonempty) :
      |(∑ x, chiA p B x) / q| ≤ ((B.card:ℝ)-1) := by
    rw [abs_div, abs_of_pos hq, div_le_iff₀ hq]
    simpa [chiA, q] using hW p hp2 B hb
  have huv : |u/q*(v/q)| ≤ (s-1)*(t-1) := by
    rw [abs_mul]
    exact mul_le_mul (hw S (card_pos.mp (by omega))) (hw T (card_pos.mp (by omega)))
      (abs_nonneg _) (by linarith)
  have hce : |c*e| ≤ 1 := by unfold c e parity; split_ifs <;> norm_num
  have hnorm : |d-(u/q)*(v/q)+c*e| ≤
      q*((s+t-1)*(gam S.card)*(gam T.card)+1) + (s+t)*s*t := by
    have hcoef : 1 ≤ (gam S.card:ℝ)*(gam T.card:ℝ) := by
      nlinarith [mul_le_mul (gam_ge _ hS) (gam_ge _ hT) (by norm_num) (by positivity)]
    have hmain := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef
      (show 0 ≤ s+t-1 by linarith)) hq.le
    have hst : 2 ≤ s*t := by nlinarith [mul_le_mul hs ht (by norm_num) (by linarith)]
    have hbudget := mul_nonneg (show 0 ≤ s+t-2 by linarith) (by linarith : 0 ≤ s*t)
    linarith [abs_add_le (d-(u/q)*(v/q)) (c*e), abs_sub d ((u/q)*(v/q))]
  have identity : (1 / (p:ℝ)) * (∑ x, tau p S x * tau p T x) -
      (if S = T then 1/(p:ℝ) else 0) = (d-(u/q)*(v/q)+c*e)/q^4 := by
    rw [tau_covariance hp2]
    dsimp only [d, u, v, c, e]
    rw [hq2]
    split_ifs <;> field_simp [hq.ne'] <;> ring
  unfold Second
  simp only [chiA, prod_empty, map_one, Int.cast_one, one_mul, card_empty, Nat.cast_zero, add_zero,
    and_true] at *
  rw [identity, abs_div, abs_of_pos (pow_pos hq 4), div_le_iff₀ (pow_pos hq 4)]
  change _ ≤ (1/q)^3 * ((s+t-1)*(gam S.card)*(gam T.card) + 1 + 1/q*(s+t)*s*t) * q^4
  convert hnorm using 1
  field_simp [hq.ne']

private theorem tau_first_formula (S A : Finset K) :
    ∑ x, chiA p A x * tau p S x =
      (sigmaRA p S A : ℝ) / p + (∑ x, chiA p A x) * parity S / p := by
  have he (x : K) : chiA p A x * tau p S x =
      chiA p A x * kernelG p S x + (chiA p A x * parity S) / p := by
    unfold tau kernelG parity
    ring
  simp_rw [he]
  rw [sum_add_distrib, sum_chiA_kernelG, ← sum_div, ← sum_mul]
  ring

theorem first_small (hW : Weil) (hp2 : p ≠ 2) (S A : Finset K) (hS : 2 ≤ S.card)
    (hA : A.card ≤ 1) : First S A := by
  let r := 1 / Real.sqrt (p:ℝ)
  let s : ℝ := S.card
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr2 : r^2 = 1/(p:ℝ) := by simp [r, one_div, inv_pow, Real.sq_sqrt hp0.le]
  have hs : 2 ≤ s := by dsimp [s]; exact_mod_cast hS
  have hg := gam_ge _ hS
  unfold First
  change |1/(p:ℝ) * _| ≤ r^2 * _
  rw [tau_first_formula, abs_mul, abs_of_pos (by positivity : 0 < 1/(p:ℝ)), hr2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases Nat.eq_zero_or_pos A.card with hzero | hpos
  · obtain rfl := card_eq_zero.mp hzero
    simp [sigmaRA_empty hp2, chiA, ZMod.card, nsmul_eq_mul, hp0.ne']
    have hpar : |parity S| ≤ 1 := by unfold parity; split_ifs <;> norm_num
    have hh := mul_le_mul (show 1 ≤ s-1 by linarith) hg (by norm_num) (by linarith)
    rw [← one_div]
    change _ ≤ (s-1)*(gam S.card) + r*s*s
    nlinarith [mul_nonneg (mul_nonneg hr (by linarith : 0 ≤ s)) (by linarith : 0 ≤ s)]
  · obtain ⟨b, rfl⟩ := card_eq_one.mp (by omega : A.card = 1)
    have hchi : ∑ x, chiA p {b} x = 0 := by
      simpa [chiA, ← Int.cast_sum] using congrArg (fun z : ℤ => (z:ℝ)) (sum_chi_sub hp2 b)
    rw [hchi, zero_mul, zero_div, add_zero, abs_div, abs_of_pos hp0]
    have hh := abs_sigmaRA_singleton hW hp2 S (card_pos.mp (by omega)) b
    have hc := abs_chiA_le_one S b
    change |(quadraticChar K _ : ℝ)| ≤ 1 at hc
    rw [card_singleton, Nat.cast_one, add_sub_cancel_right]
    change _ ≤ s*(gam S.card) + r*(s+1)*s
    have hs1 := mul_le_mul hs hg (by norm_num) (by linarith)
    have hrest := mul_nonneg hr (show 0 ≤ s*s by positivity)
    change (1/(p:ℝ)) * _ ≤ _ + (s-1)*r at hh
    linarith [show |(sigmaRA p S {b}:ℝ)| / p = (1/(p:ℝ))*|(sigmaRA p S {b}:ℝ)| by ring]

structure TwistedMoments : Prop where
  second : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ S T A : Finset (ZMod p),
    2 ≤ S.card → 2 ≤ T.card → A.Nonempty → Second S T A
  first : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ S A : Finset (ZMod p),
    2 ≤ S.card → 2 ≤ A.card → First S A

theorem TwistedMoments.toMovingRoot (H : TwistedMoments) (hW : Weil) : MovingRoot := by
  intro p hp hp2 S T A hs ht
  constructor
  · rcases A.eq_empty_or_nonempty with rfl | hA
    · exact second_empty hW hp2 S T hs ht
    · exact H.second p hp2 S T A hs ht hA
  · by_cases hA : 2 ≤ A.card
    · exact H.first p hp2 S A hs hA
    · exact first_small hW hp2 S A hs (by omega)

end Sarkozy.Target.MovingTrace
