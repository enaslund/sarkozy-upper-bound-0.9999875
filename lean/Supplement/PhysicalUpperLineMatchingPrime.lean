module

public import Supplement.PhysicalUpperLineObservedDensity

/-! One strict Paley edge under uniform endpoint measures. Its symmetric
part on mean-zero functions has norm at most 1/(p−1). -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.ConstantLine
open Finset Sarkozy.NormBoundsPaper Sarkozy.Recentering Sarkozy.F7Repair Sarkozy.Cuts
open Sarkozy.Extraction Sarkozy.SpectralC Nine.Soft.Stars.Insertion

variable {p : ℕ} [Fact p.Prime]
noncomputable abbrev u1 (p : ℕ) [NeZero p] := FiniteLaw.uniform (ZMod p)
theorem uweight (a : ZMod p) : (u1 p).weight a=1/(p:ℝ) := by simp [u1,FiniteLaw.uniform,ZMod.card,one_div]

theorem kp0 (d : ZMod p) : 0≤kP p d := by
  unfold kP
  split <;> first | exact div_nonneg (by norm_num) (sub_nonneg.mpr p_gt_one.le) | positivity

noncomputable def paleyPair (h3 : p%4=3) : FiniteLaw (ZMod p × ZMod p) where
  weight z := (u1 p).weight z.1*kP p (z.2-z.1)
  nonneg z := mul_nonneg ((u1 p).nonneg _) (kp0 _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [←mul_sum,NormBoundsPaper2.sum_shift,sum_kP (by omega : p≠2),mul_one,(u1 p).total]

theorem paley_marginals (h3 : p%4=3) (a : ZMod p) :
    mX (paleyPair h3) a=(u1 p).weight a ∧ mY (paleyPair h3) a=(u1 p).weight a := by
  constructor
  · change ∑ y,(u1 p).weight a*kP p (y-a)=_
    rw [←mul_sum,NormBoundsPaper2.sum_shift,sum_kP (by omega : p≠2),mul_one]
  · change ∑ x,(u1 p).weight x*kP p (a-x)=_
    simp only [uweight,←mul_sum,NormBoundsPaper2.sum_shift',sum_kP (by omega : p≠2),mul_one]

theorem paley_form (h3 : p%4=3) (f g : ZMod p→ℝ) :
    form (paleyPair h3) f g=(u1 p).expect (fun x=>f x*LineEdge.conv g x) := by
  change (∑ z : ZMod p×ZMod p,((u1 p).weight z.1*kP p (z.2-z.1))*(f z.1*g z.2))=_
  rw [Fintype.sum_prod_type]
  simp only [FiniteLaw.expect,LineEdge.conv,mul_sum]
  exact sum_congr rfl fun x _=>sum_congr rfl fun y _=>by ring

theorem paley_bound (h3 : p%4=3) (f g : ZMod p→ℝ) (hg : (u1 p).expect g=0) :
    |form (paleyPair h3) f g|≤rho p*nrm (u1 p) f*nrm (u1 p) g := by
  rw [paley_form]
  exact (abs_ip_le (u1 p) f (LineEdge.conv g)).trans_eq (by rw [LineEdge.conv_norm h3 _ hg];ring)

private theorem mean_disjoint (g : ZMod p→ℝ) (hg : (u1 p).expect g=0) (x : ZMod p) :
    ∑ y,kD p (y-x)*g y= -g x/((p:ℝ)-1) := by
  rw [FiniteLaw.expect_uniform,ZMod.card,div_eq_zero_iff] at hg
  have hs := hg.resolve_right (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have e (y : ZMod p) : kD p (y-x)*g y=g y/((p:ℝ)-1)-(if y=x then g x/((p:ℝ)-1) else 0) := by
    by_cases h : y=x
    · subst y; simp [kD]
    · simp only [kD,sub_ne_zero.mpr h,h,ite_false,sub_zero];ring
  rw [sum_congr rfl (fun y _=>e y),sum_sub_distrib,sum_ite_eq',←sum_div,hs]
  simp only [mem_univ,ite_true,zero_div,zero_sub,neg_div]

theorem paley_sym (h3 : p%4=3) (f g : ZMod p→ℝ) (hg : (u1 p).expect g=0) :
    |(form (paleyPair h3) f g+form (paleyPair h3) g f)/2|≤(1/((p:ℝ)-1))*nrm (u1 p) f*nrm (u1 p) g := by
  have sym : (form (paleyPair h3) f g+form (paleyPair h3) g f)/2 =
      (-1/((p:ℝ)-1))*ip (u1 p) f g := by
    have s (a b : ZMod p) : kP p (b-a)+kP p (a-b)=2*kD p (b-a) := by
      rw [←show -(b-a)=a-b by abel];exact NormBoundsPaper2.kP_sym h3 (b-a)
    have pair (u v : ZMod p→ℝ) : form (paleyPair h3) u v=
        ∑ a,∑ b,(u1 p).weight a*kP p (b-a)*(u a*v b) := by
      change (∑ z : ZMod p×ZMod p,(_*_)*(_*_))=_
      rw [Fintype.sum_prod_type]
    rw [pair f g,pair g f,sum_comm (f:=fun a b=>(u1 p).weight a*kP p (b-a)*(g a*f b)),←sum_add_distrib,sum_div]
    unfold Recentering.ip FiniteLaw.expect
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [←sum_add_distrib,sum_div]
    have e (y : ZMod p) : ((u1 p).weight x*kP p (y-x)*(f x*g y)+(u1 p).weight y*kP p (x-y)*(g y*f x))/2=
        ((u1 p).weight x*f x)*(kD p (y-x)*g y) := by
      simp only [uweight]
      linear_combination (1/(p:ℝ)*f x*g y/2)*(s x y)
    rw [sum_congr rfl (fun y _=>e y),←mul_sum,mean_disjoint g hg x]
    ring
  rw [sym,abs_mul,abs_div,abs_neg,abs_one,abs_of_pos (sub_pos.mpr p_gt_one)]
  exact (mul_le_mul_of_nonneg_left (abs_ip_le (u1 p) f g) (by have h : (1:ℝ)<p := p_gt_one;positivity)).trans_eq (by ring)

end Sarkozy.RecordInduction.UpperRepair.ConstantLine
