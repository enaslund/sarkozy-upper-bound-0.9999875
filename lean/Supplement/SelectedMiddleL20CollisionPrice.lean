module

public import Supplement.SelectedMiddleL20Nonstar
public import Supplement.SelectedMiddleL20ExtractionFactors

/-! A rational upper bound on the balanced chamber collision price across
all selected middle primes. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20
open Sarkozy.L20Cap

theorem collision_price_le {p : ℕ} (hp : 2^24≤ p) : collisionPrice p≤ 20000/(p:ℝ) := by
  let q := (p:ℝ)⁻¹
  let r := (Real.sqrt (p:ℝ))⁻¹
  have hP : (16777216:ℝ)≤ p := by exact_mod_cast hp
  have hq0 : 0≤ q := by unfold q; positivity
  have hr0 : 0≤ r := by unfold r; positivity
  have hq : q≤ 1/16777216 := by rw [one_div]; exact inv_anti₀ (by norm_num) hP
  have hr : r≤ 1/4096 := ExtractionFactors.rate hp
  have q1 : q≤ 1 := by linarith
  have t {n : ℕ} (hn : 1≤ n) : q^n≤ q := (pow_le_pow_of_le_one hq0 q1 hn).trans_eq (pow_one _)
  let pol := fun z : ℝ => 3712*z+81920*z^2+1245184*z^3+12582912*z^4+67108864*z^5
  have hpoly : pol q≤ 6 := by
    unfold pol
    nlinarith only [t (n:=2) (by decide),t (n:=3) (by decide),t (n:=4) (by decide),t (n:=5) (by decide),hq]
  have hc : Pc q-96*q≤ 6*q := by
    have h := mul_le_mul_of_nonneg_right hpoly hq0
    unfold Pc pol at *; nlinarith only [h]
  have hc0 : 0≤ Pc q-96*q := by unfold Pc; ring_nf; positivity
  have e2 : 1+Ec r q 2≤ 2 := by rw [Ec_two]; linarith
  have e3 : 1+Ec r q 3≤ 2 := by rw [Ec_three]; linarith
  have e4 : 1+Ec r q 4≤ 2 := by rw [Ec_four]; linarith
  have a2 : 0≤ 1+Ec r q 2 := by rw [Ec_two]; positivity
  have a3 : 0≤ 1+Ec r q 3 := by rw [Ec_three]; positivity
  have a4 : 0≤ 1+Ec r q 4 := by rw [Ec_four]; positivity
  have ha : Sc r q≤ 3072*q := by
    unfold Sc
    calc _ ≤ 32*q*2^2*2^3+64*q*2*2^2*2^2 := by gcongr
         _ = _ := by ring
  have hu : Uc r q≤ 64 := (pow_le_pow_left₀ a4 e4 6).trans_eq (by norm_num)
  have hd1 : 9/10≤ 1-r-24*q := by linarith
  have hd2 : 9/10≤ 1-6*q := by linarith
  have hd : 1/4≤ Lamc r q := by
    unfold Lamc
    calc (1/4:ℝ) ≤ (9/10)^4*(9/10)^2 := by norm_num
         _ ≤ _ := by gcongr
  change (Sc r q+Uc r q*(Pc q-96*q))/Lamc r q≤ _
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hd)]
  have h := mul_le_mul hu hc hc0 (by norm_num)
  have h' := mul_le_mul_of_nonneg_left hd (show 0≤ 20000*q by positivity)
  change _≤ 20000*q*Lamc r q
  nlinarith only [h,h',ha,hq0]

end Sarkozy.RecordInduction.MiddleRoot.L20
