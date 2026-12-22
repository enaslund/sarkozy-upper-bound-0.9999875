module

public import Supplement.PhysicalUpperLineMatchingPrime

/-! Quantitative estimates for transferring centered functions to the
original marginal when the normalized raw marginal has small relative error. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.ConstantLine
open Finset Sarkozy.Recentering Sarkozy.Cuts Sarkozy.F7Repair Sarkozy.UpperComparison
variable {X : Type*} [Fintype X]

theorem close_marginal (m q : FiniteLaw X) (h : ∀ x,|m.weight x-q.weight x|≤471/1000000*q.weight x)
    (f : X→ℝ) (hf : q.expect f=0) :
    |m.expect f|≤471/1000000*nrm q f ∧ nrm m f≤1001/1000*nrm q f := by
  have n : nrm q (fun x=>|f x|)=nrm q f := by
    unfold nrm ip
    simp only [←sq,sq_abs]
  have ab : q.expect (fun x=>|f x|)≤nrm q f :=
    ((le_abs_self _).trans (abs_expect_le_nrm q (fun x=>|f x|))).trans_eq n
  have m0 : m.expect f=∑ x,(m.weight x-q.weight x)*f x := by
    simp only [sub_mul,sum_sub_distrib]
    change m.expect f=m.expect f-q.expect f
    rw [hf,sub_zero]
  constructor
  · rw [m0]
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (g:=fun x=>(471/1000000)*(q.weight x*|f x|)) (fun x _=>?_)).trans
    · rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left ab (by norm_num)
    · rw [abs_mul,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)
  · refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (nrm_nonneg ..))
    rw [mul_pow,nrm_sq_expect,nrm_sq_expect,←FiniteLaw.expect_const_mul]
    apply sum_le_sum
    intro x _
    change m.weight x*f x^2≤q.weight x*((1001/1000)^2*f x^2)
    have d : m.weight x≤q.weight x*(1001/1000)^2 := by linarith [(abs_le.mp (h x)).2,q.nonneg x]
    exact (mul_le_mul_of_nonneg_right d (sq_nonneg _)).trans_eq (by ring)

theorem residual_small (ν : FiniteLaw (X×X)) (m : FiniteLaw X)
    (h : ∀ x,|m.weight x-mX ν x|≤471/1000000*mX ν x ∧ |m.weight x-mY ν x|≤471/1000000*mY ν x) :
    LE.residualCap ν m (1/1000000)≤1/1000 := by
  have d {a b : ℝ} (hb : 0<b) (hab : |a-b|≤471/1000000*b) : |a/b-1|≤471/1000000 := by
    rw [show a/b-1=(a-b)/b by field_simp,abs_div,abs_of_pos hb,div_le_iff₀ hb]
    exact hab
  have L := nrm_le_of_abs_le (resX ν) (δ:=tu ν m) (by norm_num : (0:ℝ)≤471/1000000)
    (fun x=>d (resX_pos ν x) (h x.1).1)
  have R := nrm_le_of_abs_le (resY ν) (δ:=tv ν m) (by norm_num : (0:ℝ)≤471/1000000)
    (fun x=>d (resY_pos ν x) (h x.1).2)
  unfold LE.residualCap
  linarith only [max_le L R]

theorem cap_small (e : ℝ) (he : e≤1/1000) :
    denseFN 1 (471/1000000) 9 (1/1000000) e≤943/1000000 := by
  norm_num [denseFN]
  linarith

end Sarkozy.RecordInduction.UpperRepair.ConstantLine
