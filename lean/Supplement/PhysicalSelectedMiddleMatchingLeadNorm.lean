module

public import Supplement.PhysicalSelectedMiddleMatchingPrimeStar

/-! The exact physical one-prime Paley-star norm and monotonicity up to the
least prime of a block. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.NormBoundsPaper3 Sarkozy.MiddleComparison Sarkozy.NormBoundsPaper2

variable {p : ℕ} [Fact p.Prime]

theorem lead_zero : lead (0 : Triple p→ℝ) 0=0 := by simp only [lead,posPart,red,Pi.zero_apply,mul_zero,zero_mul,sum_const_zero]

theorem prime_lead_norm (hp : 3 ≤ p) (h3 : p%4=3) (u v : Triple p→ℝ)
    (hu : ∑x,m3 p x*u x=0) (hv : ∑x,m3 p x*v x=0) :
    |lead u v| ≤ (Real.sqrt p/((p:ℝ)-1))*Real.sqrt (∑x,m3 p x*u x^2)*Real.sqrt (∑x,m3 p x*v x^2) := by
  let R := ((p:ℝ)-2)*volume p
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have h0 : 0 < (p:ℝ) := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 < (p:ℝ)-2 := by linarith
  have hR : 0 ≤ R := mul_nonneg h2.le (M3_pos hp).le
  have hb := bCD h3 (red_offDiag u) (red_offDiag v) (red_sum_zero hp hu) (red_sum_zero hp hv)
  have hs := sqrt_scale (K:=(p:ℝ)*Real.sqrt p) (c:=R) (by positivity) hR (red_sq_m3 hp u) (red_sq_m3 hp v)
  have hg : 1/(volume p)^2*((p:ℝ)*Real.sqrt p*R)=Real.sqrt p/((p:ℝ)-1) := by
    dsimp [R,volume]
    field_simp [h0.ne',h1.ne',h2.ne']
  rw [lead,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/(volume p)^2)]
  calc _ ≤ 1/(volume p)^2*((p:ℝ)*Real.sqrt p*R*Real.sqrt (∑x,m3 p x*u x^2)*Real.sqrt (∑x,m3 p x*v x^2)) :=
         mul_le_mul_of_nonneg_left (hb.trans hs) (by positivity)
       _ = _ := by rw [←hg];ring

omit [Fact p.Prime] in
theorem reciprocal_rates {b : ℝ} (hb : 256 ≤ b) (hp : b ≤ (p:ℝ)) :
    let r := 1/Real.sqrt b
    0 < r ∧ r ≤ 1/16 ∧ 1/Real.sqrt (p:ℝ) ≤ r ∧ 1/(p:ℝ) ≤ r^2 ∧
      1/((p:ℝ)*Real.sqrt p) ≤ r^3 ∧ Real.sqrt p/((p:ℝ)-1) ≤ r/(1-1/b) := by
  have hb0 : 0 < b := by linarith
  have hp0 : (0:ℝ) < p := hb0.trans_le hp
  have hb1 : 0 < b-1 := by linarith
  have hp1 : (0:ℝ) < p-1 := by linarith
  have hrb := Real.sqrt_pos.mpr hb0
  have hrp := Real.sqrt_pos.mpr hp0
  have hs : Real.sqrt b ≤ Real.sqrt p := Real.sqrt_le_sqrt hp
  have hh : (16:ℝ) ≤ Real.sqrt b := by nlinarith only [Real.sq_sqrt hb0.le,hrb,hb]
  have hR := one_div_le_one_div_of_le hrb hs
  have sqR : (1/Real.sqrt b)^2=1/b := by rw [div_pow,one_pow,Real.sq_sqrt hb0.le]
  have hQ : 1/(p:ℝ) ≤ 1/b := one_div_le_one_div_of_le hb0 hp
  refine ⟨one_div_pos.mpr hrb,one_div_le_one_div_of_le (by norm_num) hh,hR,by rw [sqR];exact hQ,?_,?_⟩
  · calc 1/((p:ℝ)*Real.sqrt p)=(1/(p:ℝ))*(1/Real.sqrt p) := by ring
         _ ≤ (1/b)*(1/Real.sqrt b) := mul_le_mul hQ hR (one_div_pos.mpr hrp).le (one_div_pos.mpr hb0).le
         _ = _ := by rw [←sqR];ring
  · have d1 : 0 < 1-1/b := by rw [sub_pos,div_lt_one hb0];linarith
    have d2 : 1-1/b ≤ 1-1/(p:ℝ) := by linarith only [hQ]
    have e : Real.sqrt p/((p:ℝ)-1)=(1/Real.sqrt (p:ℝ))/(1-1/(p:ℝ)) := by
      have hD : 1-1/(p:ℝ)≠0 := (d1.trans_le d2).ne'
      field_simp [hp0.ne',hp1.ne',hrp.ne',hD]
      nlinarith only [Real.sq_sqrt hp0.le,show (p:ℝ)*(Real.sqrt p)^2=(p:ℝ)*p by rw [Real.sq_sqrt hp0.le]]
    rw [e]
    exact div_le_div₀ (one_div_pos.mpr hrb).le hR d1 d2

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
