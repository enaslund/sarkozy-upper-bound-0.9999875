module

public import Supplement.PhysicalProductionClique
public import Sarkozy.DensityMoments.PrefixAllowance
public import Sarkozy.Interpolation.SquarePairEndpoints

/-! The two-draw moment of the small-prime digit clique. A digit contains two independent
high digits above a strict square pair. Fair sampling with replacement adds half of the
diagonal to the averaged square-pair operator. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Finset Sarkozy.DensityMoments Sarkozy.CliqueCopies Sarkozy.Interpolation Sarkozy.InvariantPair
  Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.MainTarget

/-- Numeric comparison at the exponent of the physical density increment. -/
theorem small_digit_gate {p : ℕ} (h5 : p = 5 ∨ 13 ≤ p) (ht : p < 2^16) :
    ((1 + 1/(Real.sqrt p-1))/2) * ((p:ℝ)^2)^(params.densityExponent-1) ≤
      2/params.densityExponent-1 := by
  let θ := params.densityExponent
  have hθ : 0 ≤ θ-1 := by norm_num [θ,params]
  rcases h5 with rfl|h13
  · have hroot : (20:ℝ)/9 ≤ Real.sqrt 5 := by
      nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg 5]
    have hρ : (1 + 1/(Real.sqrt 5-1))/2 ≤ (10:ℝ)/11 := by
      have hh : 1/(Real.sqrt 5-1) ≤ (9:ℝ)/11 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      linarith
    have hdim : ((5:ℝ)^2)^(θ-1) ≤ (53:ℝ)/50 := by
      calc _ ≤ ((5:ℝ)^2)^((1:ℝ)/64) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [θ,params])
           _ ≤ (53:ℝ)/50 := (Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0:ℝ)<64)).mp (by
             rw [← Real.rpow_mul (by norm_num)]
             norm_num)
    have hh := mul_le_mul hρ hdim (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    change _ * ((5:ℝ)^2)^(θ-1) ≤ _
    exact hh.trans (by norm_num [params])
  · have hp : (13:ℝ) ≤ p := by exact_mod_cast h13
    have hroot : (18:ℝ)/5 ≤ Real.sqrt p := by
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg p : 0 ≤ (p:ℝ)),Real.sqrt_nonneg (p:ℝ),hp]
    have hρ : (1 + 1/(Real.sqrt p-1))/2 ≤ (9:ℝ)/13 := by
      have hh : 1/(Real.sqrt p-1) ≤ (5:ℝ)/13 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      linarith
    have hdim : ((p:ℝ)^2)^(θ-1) ≤ (7:ℝ)/5 := by
      have ht' : (p:ℝ) ≤ 2^16 := by exact_mod_cast ht.le
      have hc : (p:ℝ)^2 ≤ 2^32 := (pow_le_pow_left₀ (Nat.cast_nonneg p) ht' 2).trans_eq (by norm_num)
      calc _ ≤ (2^32:ℝ)^(θ-1) := Real.rpow_le_rpow (by positivity) hc hθ
           _ ≤ (2^32:ℝ)^((3:ℝ)/200) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [θ,params])
           _ = (2:ℝ)^((12:ℝ)/25) := by rw [← Real.rpow_natCast (2:ℝ) 32,← Real.rpow_mul (by norm_num)]; norm_num
           _ ≤ (7:ℝ)/5 := (Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0:ℝ)<25)).mp (by
             rw [← Real.rpow_mul (by norm_num)]
             norm_num)
    exact (mul_le_mul hρ hdim (Real.rpow_nonneg (by positivity) _) (by norm_num)).trans (by norm_num [params])

theorem small_prime_gate {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p%4 ≠ 3) (ht : p < 2^16) :
    ((1 + 1/(Real.sqrt p-1))/2) * ((p:ℝ)^2)^(params.densityExponent-1) ≤
      2/params.densityExponent-1 := by
  apply small_digit_gate _ ht
  clear ht
  by_cases h13 : 13 ≤ p
  · exact Or.inr h13
  · have hmax : p ≤ 12 := by omega
    have hmin := hp.two_le
    interval_cases p <;> norm_num at *

variable (p : ℕ) [Fact p.Prime]

private theorem digit_square_covariance (h2 : p ≠ 2) (f : Digit p → ℝ)
    (hf : (FiniteLaw.uniform (Digit p)).expect f = 0) :
    (digitPairLaw p).expect (fun ω => f (pairB p ω)*f (pairA p ω)) ≤
      (1/(Real.sqrt p-1)) * (FiniteLaw.uniform (Digit p)).lpNorm 2 f ^ 2 := by
  let g := digitAvg f
  let μ := uniformOn (classSet (p := p) 1) (classSet_nonempty h2 (Or.inl rfl))
  have hg : (FiniteLaw.uniform (ZMod p)).expect g = 0 := (expect_digit f).symm.trans hf
  have hp1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hρ : 0 ≤ 1/(Real.sqrt p-1) := by
    have hs : 1 < Real.sqrt (p:ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hp1
    positivity
  have he : μ.expect (fun z => g (z 0)*g (z 1)) = centredForm μ.weight g g := by
    have hg' : (∑ x, g x)/(Fintype.card (ZMod p):ℝ) = 0 := by simpa only [FiniteLaw.expect_uniform] using hg
    rw [centredForm,hg',zero_mul,sub_zero]
    rfl
  rw [expect_pairB_pairA,expect_strictSquarePair h2 (fun x y => digitAvg f x * digitAvg f y)]
  change μ.expect (fun z => g (z 0)*g (z 1)) ≤ _
  rw [he]
  have hs := class_L2 (p := p) h2 (Or.inl rfl) g g
  rw [DensityUpgrade.conditioningNorm_eq_lpNorm] at hs
  have hn := pow_le_pow_left₀ ((FiniteLaw.uniform (ZMod p)).lpNorm_nonneg 2 g) (lpNorm_digitAvg_le (by norm_num : (1:ℝ)≤2) f) 2
  refine ((le_abs_self _).trans hs).trans ?_
  rw [mul_assoc,← pow_two]
  exact mul_le_mul_of_nonneg_left hn hρ

private theorem lpNorm_two_sq (μ : FiniteLaw (Digit p)) (f : Digit p → ℝ) :
    μ.lpNorm 2 f ^ 2 = μ.expect (fun x => f x^2) := by
  have h := μ.lpNorm_rpow (by norm_num : (2:ℝ) ≠ 0) f
  simpa only [Real.rpow_two,FiniteLaw.moment,sq_abs] using h

theorem pairAvg_eq_mean {Ω X : Type*} (a b : Ω → X) (ω : Ω) (f : X → ℝ) :
    pairAvg a b ω f = (f (a ω)+f (b ω))/2 := by
  simp only [pairAvg,coin,FiniteLaw.expect_uniform,Fintype.sum_bool,label,Bool.cond_true,Bool.cond_false,Fintype.card_bool,Nat.cast_ofNat]

/-- The square of the conditional digit average has the unit norm at the
published two-draw exponent. -/
theorem small_digit_second_moment (h2 : p ≠ 2) (h3 : p%4 ≠ 3) (ht : p < 2^16)
    (f : Digit p → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (digitPairLaw p).expect (fun ω => pairAvg (pairB p) (pairA p) ω f ^ 2) ≤
      (FiniteLaw.uniform (Digit p)).lpNorm (2/params.densityExponent) f ^ 2 := by
  let U := FiniteLaw.uniform (Digit p)
  let μ := digitPairLaw p
  let m := U.expect f
  let g := fun x => f x - m
  let r := 2/params.densityExponent
  let rho :=  (1 + 1/(Real.sqrt p-1))/2
  have hr : 1 < r := by norm_num [r,params]
  have hr' : r ≤ 2 := by norm_num [r,params]
  have hrho : 0 ≤ rho := by
    have hp1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hs : 1 < Real.sqrt (p:ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hp1
    dsimp only [rho]
    positivity
  have hzero : U.expect g = 0 := by simp only [g,m,FiniteLaw.expect_sub,FiniteLaw.expect_const,sub_self]
  have hgB := (pairB_uniform h2 g).trans hzero
  have hgA := (pairA_uniform h2 g).trans hzero
  have hcross := digit_square_covariance p h2 g hzero
  have hsq : μ.expect (fun ω => pairAvg (pairB p) (pairA p) ω f ^ 2) =
      m^2 + (U.lpNorm 2 g^2 + μ.expect (fun ω => g (pairB p ω)*g (pairA p ω)))/2 := by
    have hz (ω) : pairAvg (pairB p) (pairA p) ω f ^ 2 =
        m^2 + (m*g (pairB p ω)+m*g (pairA p ω)) +
          (g (pairB p ω)^2 + g (pairA p ω)^2 + 2*(g (pairB p ω)*g (pairA p ω)))/4 := by
      rw [pairAvg_eq_mean]
      dsimp only [g]
      ring
    rw [μ.expect_congr hz,FiniteLaw.expect_add,FiniteLaw.expect_add,FiniteLaw.expect_const,
      FiniteLaw.expect_add,FiniteLaw.expect_const_mul,FiniteLaw.expect_const_mul,hgB,hgA]
    have hB₂ : μ.expect (fun ω => g (pairB p ω)^2) = U.expect (fun x => g x^2) := pairB_uniform h2 (fun x => g x^2)
    have hA₂ : μ.expect (fun ω => g (pairA p ω)^2) = U.expect (fun x => g x^2) := pairA_uniform h2 (fun x => g x^2)
    simp only [div_eq_mul_inv,FiniteLaw.expect_mul_const,FiniteLaw.expect_add,FiniteLaw.expect_const_mul,hB₂,hA₂,lpNorm_two_sq]
    ring
  have hcomp := pow_le_pow_left₀ (U.lpNorm_nonneg 2 g) (lpNorm_le_card_rpow_mul_lpNorm (lt_trans zero_lt_one hr) hr' g) 2
  have hex : ((Fintype.card (Digit p):ℝ) ^ (1/r-1/2)) ^ 2 = ((p:ℝ)^2)^(params.densityExponent-1) := by
    rw [Fintype.card_prod,ZMod.card,Fintype.card_fin,Nat.cast_mul,← pow_two,← Real.rpow_natCast _ 2,← Real.rpow_mul (by positivity)]
    congr 1
    norm_num [r,params]
  rw [mul_pow,hex] at hcomp
  have hgate := small_prime_gate (Fact.out : p.Prime) h2 h3 ht
  have hconv := U.lpNorm_uniform_convexity hr hr' f hf
  change m^2 + (r-1)*U.lpNorm r g^2 ≤ U.lpNorm r f^2 at hconv
  have hmul := (mul_le_mul_of_nonneg_left hcomp hrho).trans ((mul_assoc _ _ _).symm.le.trans
    (mul_le_mul_of_nonneg_right hgate (sq_nonneg (U.lpNorm r g))))
  rw [hsq]
  change m^2 + (_ + _)/2 ≤ U.lpNorm r f^2
  dsimp only [rho] at hmul
  linarith only [hcross,hmul,hconv]

end Sarkozy.RecordInduction.Production
