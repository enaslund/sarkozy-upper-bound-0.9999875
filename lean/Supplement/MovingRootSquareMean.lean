module

public import Supplement.MovingRootResidual

/-! The exact untwisted covariance bounds the square mean of each moving-root trace.
Cauchy–Schwarz then gives the required twisted moments when their printed
coefficient is at least the square root of the prime. -/

@[expose] public section

namespace Sarkozy.Target.MovingTrace

open Finset Sarkozy.SecondOrder

variable {p : ℕ} [hp : Fact p.Prime]
local notation "K" => ZMod p

private theorem chiA_square_le_one (S : Finset K) (x : K) : chiA p S x ^ 2 ≤ 1 := by
  simpa using sq_le_sq' (abs_le.mp (abs_chiA_le_one S x)).1
    (abs_le.mp (abs_chiA_le_one S x)).2

/-- The trace has total square mass at most one, including its parity correction. -/
theorem tau_square_mass (hp2 : p ≠ 2) (S : Finset K) (hS : S.Nonempty) :
    ∑ x, tau p S x ^ 2 ≤ 1 := by
  obtain ⟨a, ha⟩ := hS
  have hchi : ∑ x, chiA p S x * chiA p S x ≤ (p : ℝ) - 1 := by
    have hz : chiA p S a = 0 := by simp [chiA, prod_eq_zero ha (sub_self a)]
    have hpoint (x : K) : chiA p S x * chiA p S x ≤ 1 - (if x = a then 1 else 0 : ℝ) := by
      split_ifs with h
      · simp [h, hz]
      · simpa [sq] using chiA_square_le_one S x
    simpa [sum_sub_distrib, ZMod.card] using sum_le_sum (s := univ) fun x _ => hpoint x
  have hpar : parity S * parity S ≤ 1 := by unfold parity; split_ifs <;> norm_num
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hcov := tau_covariance hp2 S S
  rw [eq_div_iff (pow_ne_zero _ hp0.ne')] at hcov
  have hpow : (1/(p:ℝ)) * (∑ x, tau p S x * tau p S x) * p^3 =
      (∑ x, tau p S x ^ 2) * p^2 := by simp_rw [sq (tau p S _)]; field_simp
  rw [hpow] at hcov
  apply (mul_le_mul_iff_left₀ (pow_pos hp0 2)).mp
  rw [one_mul, hcov]
  linarith [mul_le_mul_of_nonneg_left hchi hp0.le, mul_le_mul_of_nonneg_left hpar hp0.le,
    sq_nonneg (∑ y, chiA p S y)]

/-- Cauchy–Schwarz gives an unconditional bound of √p for the unnormalized first moment. -/
theorem abs_twisted_sum_le_sqrt (hp2 : p ≠ 2) (S A : Finset K) (hS : S.Nonempty) :
    |∑ x, chiA p A x * tau p S x| ≤ Real.sqrt p := by
  apply Real.abs_le_sqrt
  apply (sum_mul_sq_le_sq_mul_sq univ _ _).trans
  have hchi : ∑ x, chiA p A x ^ 2 ≤ (p : ℝ) := by
    simpa [ZMod.card] using sum_le_sum (s := univ) fun x _ => chiA_square_le_one A x
  simpa using mul_le_mul hchi (tau_square_mass hp2 S hS) (sum_nonneg fun _ _ => sq_nonneg _)
    (Nat.cast_nonneg p : (0:ℝ) ≤ p)

/-- A bounded twist cannot raise the absolute mixed second moment above one. -/
theorem abs_twisted_sum_mul_le_one (hp2 : p ≠ 2) (S T A : Finset K)
    (hS : S.Nonempty) (hT : T.Nonempty) :
    |∑ x, chiA p A x * tau p S x * tau p T x| ≤ 1 := by
  have hchi : ∑ x, (chiA p A x * tau p S x)^2 ≤ 1 := by
    apply le_trans _ (tau_square_mass hp2 S hS)
    exact sum_le_sum fun x _ => by
      rw [mul_pow]
      simpa using mul_le_mul_of_nonneg_right (chiA_square_le_one A x) (sq_nonneg (tau p S x))
  have h := (sum_mul_sq_le_sq_mul_sq univ (fun x => chiA p A x * tau p S x) (tau p T)).trans
    (mul_le_mul hchi (tau_square_mass hp2 T hT) (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one)
  simpa using Real.abs_le_sqrt h

/-- Only the twists below the Cauchy–Schwarz threshold require cancellation estimates. -/
structure SmallConductorMoments : Prop where
  second : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ S T A : Finset (ZMod p),
    2 ≤ S.card → 2 ≤ T.card → A.Nonempty →
    ((S.card : ℝ) + T.card + A.card - 1) * gam S.card * gam T.card + 1 < Real.sqrt p →
    Second S T A
  first : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ S A : Finset (ZMod p),
    2 ≤ S.card → 2 ≤ A.card → ((S.card : ℝ) + A.card - 1) * gam S.card < Real.sqrt p →
    First S A

theorem SmallConductorMoments.toTwistedMoments (H : SmallConductorMoments) : TwistedMoments := by
  constructor
  · intro p hp hp2 S T A hs ht ha
    by_cases hsmall : ((S.card : ℝ) + T.card + A.card - 1) * gam S.card * gam T.card + 1 < Real.sqrt p
    · exact H.second p hp2 S T A hs ht ha hsmall
    have hq : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp.out.pos)
    have hbound := abs_twisted_sum_mul_le_one hp2 S T A (card_pos.mp (by omega)) (card_pos.mp (by omega))
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
    unfold Second
    simp only [ha.ne_empty, and_false, ↓reduceIte, sub_zero, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / (p : ℝ))]
    apply (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 1 / (p : ℝ))).trans
    rw [mul_one, ← Real.sq_sqrt hp0.le, Real.sqrt_sq hq.le]
    rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (pow_pos hq 3)]
    have hr : 1 / Real.sqrt (p:ℝ) * (S.card + T.card + A.card) * S.card * T.card ≥ 0 := by positivity
    calc
      _ = Real.sqrt (p : ℝ) := by field_simp
      _ ≤ _ := by linarith only [le_of_not_gt hsmall, hr]
  · intro p hp hp2 S A hs ha
    by_cases hsmall : ((S.card : ℝ) + A.card - 1) * gam S.card < Real.sqrt p
    · exact H.first p hp2 S A hs ha hsmall
    have hbound := abs_twisted_sum_le_sqrt hp2 S A (card_pos.mp (by omega))
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
    dsimp only [First]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (p : ℝ)), div_pow, one_pow, Real.sq_sqrt hp0.le]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hr : 0 ≤ 1 / Real.sqrt (p:ℝ) * (S.card + A.card) * S.card := by positivity
    linarith only [hbound, le_of_not_gt hsmall, hr]

end Sarkozy.Target.MovingTrace
