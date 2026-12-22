module

public import Supplement.SelectedOrdinaryPrincipalMass
public import Supplement.SelectedOrdinaryPrincipalGram

/-! Uniform scalar prices for the leading 26,712 and the first error term. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
open Finset

theorem price_one {r u d q l a : ℝ} (r0 : 0≤r) (r1 : r≤1/10^7) (um : u≤3210)
    (d0 : 0≤d) (q0 : 0≤q) (l0 : 0≤l) (la : l≤16*a) :
    (1+u*r)*r^2*(q+d*r*l^2)≤r^2*((1+3210*r)*q+(257*r)*(d*a^2)) := by
  have pair := mul_le_mul um r1 r0 (by norm_num)
  have g : 1+u*r≤257/256 := by linarith only [pair]
  have hq := mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_right um r0)) q0
  have hl := pow_le_pow_left₀ l0 la 2
  have he := mul_le_mul g hl (sq_nonneg l) (by norm_num)
  have error := mul_le_mul_of_nonneg_left he (mul_nonneg d0 r0)
  calc _ = r^2*((1+u*r)*q+d*r*((1+u*r)*l^2)) := by ring
       _ ≤ r^2*((1+3210*r)*q+d*r*((257/256)*(16*a)^2)) := mul_le_mul_of_nonneg_left (add_le_add hq error) (sq_nonneg r)
       _ = _ := by ring

noncomputable def errorWeight (T : Finset I) : ℝ :=
  9*(absMass T:ℝ)^2+(if T.card≤2 then 2833*(absMass T:ℝ)^2 else 0)

theorem summed_error : (∑T∈supports,errorWeight T)≤9*23040+2833*2376 := by
  have all : (∑T∈supports,(absMass T:ℝ)^2)≤23040 := by exact_mod_cast total_abs_sq
  have small : (∑T∈smalls,(absMass T:ℝ)^2)≤2376 := by exact_mod_cast small_abs_sq
  simp only [errorWeight,sum_add_distrib,←sum_filter,←mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left all (by norm_num)) (mul_le_mul_of_nonneg_left small (by norm_num))

theorem final_price {r : ℝ} (r0 : 0≤r) :
    r^2*((1+3210*r)*26712+(257*r)*(9*23040+2833*2376:ℝ))≤((1634381/10000+5900000*r)*r)^2 := by
  have inner : (1+3210*r)*26712+(257*r)*(9*23040+2833*2376:ℝ)≤(1634381/10000+5900000*r)^2 := by
    nlinarith only [r0,sq_nonneg r]
  exact (mul_le_mul_of_nonneg_left inner (sq_nonneg r)).trans_eq (by ring)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
