module

public import Supplement.SelectedMiddleL20MidpointVariance

/-! A rational majorant for the physical midpoint variance, scaled by p.
All estimates keep the leading constant 20 to within 0.00004. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Completions.Midpoint
open Sarkozy.Variance.RootMarginal

private theorem small {q r : ℝ} (hq : 0≤ q) (hr : 0≤ r) (hR : r≤ 1/4096) (hqr : q=r^2) :
    aP q r≤ (41/10)*q ∧ (1+upsPlus q r)^2≤ 101/100 ∧ slope q r≤ 2+12*r ∧
      1-23*r≤ lowerProd q r ∧ Real.sqrt (moment q r)≤ r*(223607/100000+9*r) := by
  have hqR : q≤ r/4096 := by rw [hqr]; nlinarith [mul_nonneg hr (sub_nonneg.mpr hR)]
  have hq1 : q≤ 1/16777216 := by linarith
  have huv : 1+upsPlus q r≤ 1003/1000 := by unfold upsPlus; linarith
  have hu0 : 0≤ 1+upsPlus q r := by unfold upsPlus; positivity
  have ha1 : 997/1000≤ 1-3*q := by linarith
  have ha2 : 997/1000≤ 1-upsMinus q r := by unfold upsMinus; linarith
  have ha3 : 997/1000≤ 1-upsMinus q r-16*q := by unfold upsMinus; linarith
  have hd2 : 0<1-upsMinus q r := lt_of_lt_of_le (by norm_num) ha2
  have hd3 : 0<1-upsMinus q r-16*q := lt_of_lt_of_le (by norm_num) ha3
  have ha : aP q r≤ (41/10)*q := by
    calc _ = q*(4/(1-3*q)*((1+upsPlus q r)^2/((1-upsMinus q r)*(1-upsMinus q r-16*q)))) := by unfold aP; ring
         _ ≤ q*(4/(997/1000)*((1003/1000)^2/((997/1000)*(997/1000)))) := by gcongr
         _ ≤ _ := by linarith
  have hu := pow_le_pow_left₀ hu0 huv 2
  have hsl : slope q r≤ 2+12*r := by unfold slope; linarith
  have hx : 0≤ upsTimes q r := by unfold upsTimes; positivity
  have hxe : 0≤ upsTimes q r+16*q := by positivity
  have hcl : 0≤ 1-24*aP q r := by linarith
  have hlow : 1-23*r ≤ lowerProd q r := by
    unfold lowerProd
    have hAX : 0≤ aP q r := by
      unfold aP
      exact mul_nonneg (div_nonneg (by positivity) (by linarith))
        (div_nonneg (sq_nonneg _) (mul_nonneg hd2.le hd3.le))
    have f1 : 1-(upsTimes q r+(upsTimes q r+16*q)) ≤ (1-upsTimes q r)*(1-upsTimes q r-16*q) := by
      nlinarith only [mul_nonneg hx hxe]
    have f2 := mul_le_mul_of_nonneg_right f1 hcl
    have f3 := mul_nonneg (add_nonneg hx hxe) hAX
    unfold upsTimes at f2 f3 ⊢
    nlinarith only [f2,f3,ha,hqR,hr]
  refine ⟨ha,hu.trans (by norm_num),hsl,hlow,?_⟩
  have hz0 : 0<1-11*q := by linarith
  have hz : 1-11*q≤ Z4 q := by
    unfold Z4; nlinarith only [mul_nonneg (sq_nonneg q) (show 0≤ 31-21*q by linarith)]
  have hZ := hz0.trans_le hz
  have hq2 := mul_le_mul_of_nonneg_left hq1 hq
  have hrq := mul_le_mul_of_nonneg_right hR hq
  have hN : 5+34*r+11*q^2 ≤ (5+40*r)*(1-11*q) := by nlinarith only [hq2,hrq,hqR,hr]
  have hs : 5+40*r≤ (223607/100000+9*r)^2 := by nlinarith only [hr,sq_nonneg r]
  have one := mul_le_mul hs hz hz0.le (sq_nonneg _)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  unfold moment
  rw [div_le_iff₀ hZ]
  have fin := mul_le_mul_of_nonneg_left (hN.trans one) hq
  rw [mul_pow,←hqr]
  nlinarith only [fin]

/-- Numerator for the variance amplitude divided by r. -/
def amplitude {α : Type*} [Field α] (t : α) : α :=
  (2+12*t)*(223607/100000+9*t)+(16*(2+12*t)+50)*t

/-- A rational expression in an upper endpoint for p^{-1/2}. -/
def majorant {α : Type*} [Field α] (t : α) : α := amplitude t^2/(1-23*t)^2

theorem scaled {p : ℕ} (hp : 2^24≤ p) {R : ℝ} (hR : R≤ 1/4096) (hrR : r p≤ R) :
    (p:ℝ)*price p≤ majorant R := by
  have hP : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hq : 0≤ q p := by unfold q; positivity
  have hr : 0≤ r p := by unfold r; positivity
  have hR0 := hr.trans hrR
  have hqr : q p=r p^2 := by unfold q r; rw [div_pow,Real.sq_sqrt hP.le,one_pow]
  have qeq : (p:ℝ)*r p^2=1 := by rw [←hqr,q]; field_simp
  obtain ⟨ha,hu,hs,hl,hm⟩ := small hq hr (hrR.trans hR) hqr
  have hbig : 0<1-23*R := by linarith
  have hlow : 1-23*R≤ lowerProd (q p) (r p) := (by linarith : 1-23*R≤ 1-23*r p).trans hl
  have hs0 : 0≤ slope (q p) (r p) := by unfold slope; positivity
  have ha0 := rootMarginal_aP_nonneg (q:=q p) (r:=r p) (by unfold q; positivity) hr (factors (p:=p) (by omega)).1
  have Hoff : offset (q p) (r p)≤ (16*(2+12*R)+50)*q p := by
    unfold offset
    have H := mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ)≤ 12)) hu (sq_nonneg _) (by positivity)
    have H1 := mul_le_mul_of_nonneg_right hs (show 0≤ 16*q p by positivity)
    have H2 := mul_le_mul_of_nonneg_right hrR hq
    nlinarith only [H,H1,H2,hq]
  have hmain : slope (q p) (r p)*Real.sqrt (moment (q p) (r p))+offset (q p) (r p) ≤ r p*amplitude R := by
    have A : slope (q p) (r p)≤ 2+12*R := by linarith
    have B : Real.sqrt (moment (q p) (r p))≤ r p*(223607/100000+9*R) :=
      hm.trans (mul_le_mul_of_nonneg_left (by linarith) hr)
    have C := mul_le_mul A B (Real.sqrt_nonneg _) (by positivity)
    have T : q p≤ r p*R := by rw [hqr,pow_two]; gcongr
    have U := mul_le_mul_of_nonneg_left T (show 0≤ 16*(2+12*R)+50 by positivity)
    unfold amplitude
    nlinarith only [Hoff,C,U]
  have hoff0 : 0≤ offset (q p) (r p) := by unfold offset; positivity
  have hh := pow_le_pow_left₀ (add_nonneg (mul_nonneg hs0 (Real.sqrt_nonneg _)) hoff0) hmain 2
  have hg := div_le_div₀ (sq_nonneg _) hh (sq_pos_of_pos hbig) (pow_le_pow_left₀ hbig.le hlow 2)
  calc (p:ℝ)*price p ≤ (p:ℝ)*((r p*amplitude R)^2/(1-23*R)^2) := mul_le_mul_of_nonneg_left hg hP.le
       _ = majorant R := by rw [mul_pow,←mul_div_assoc,←mul_assoc,qeq,one_mul]; rfl

end Sarkozy.RecordInduction.MiddleRoot.L20.Completions.Midpoint
