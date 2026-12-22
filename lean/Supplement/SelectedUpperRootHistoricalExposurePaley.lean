module

public import Sarkozy.SecondOrder.WeightedStars
public import Sarkozy.ProbabilityConstructions
public import Supplement.SelectedUpperRootHistoricalDegreeVariance

/-! The mean square of a prescribed quadratic sign in one erased fibre is
estimated directly by the exact two-root autocorrelation. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
open Finset Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.SpectralD
variable {p : ℕ} [Fact p.Prime]

noncomputable def different (B : Finset (ZMod p)) (a : ZMod p) : ℝ :=
  ((B.erase a).card:ℝ)/B.card

noncomputable def signMass (B : Finset (ZMod p)) (s : ℤ) (a : ZMod p) : ℝ :=
  ((B.filter fun b=>quadraticChar (ZMod p) (b-a)=s).card:ℝ)/B.card

private theorem sign_identity (s : ℤ) (hs : s=1 ∨ s= -1) (b a : ZMod p) :
    2*(if quadraticChar (ZMod p) (b-a)=s then (1:ℝ) else 0)-(if b≠a then 1 else 0)
      = (s:ℝ)*(quadraticChar (ZMod p) (b-a):ℤ) := by
  by_cases hb : b=a
  · subst b; rcases hs with rfl|rfl <;> simp
  · rcases quadraticChar_dichotomy (sub_ne_zero.mpr hb) with h|h <;> rcases hs with rfl|rfl <;> norm_num [h,hb]

theorem sign_deviation (B : Finset (ZMod p)) (s : ℤ) (hs : s=1 ∨ s= -1) (a : ZMod p) :
    2*signMass B s a-different B a =
      (s:ℝ)*(∑ b∈B,((quadraticChar (ZMod p) (b-a):ℤ):ℝ))/B.card := by
  have hd : ∑ b∈B,(if b≠a then (1:ℝ) else 0)=((B.erase a).card:ℝ) := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have h : (B.filter fun b=>b≠a)=B.erase a := by ext b; simp [and_comm]
    rw [h]
  have hs' : ∑ b∈B,(if quadraticChar (ZMod p) (b-a)=s then (1:ℝ) else 0) =
      ((B.filter fun b=>quadraticChar (ZMod p) (b-a)=s).card:ℝ) := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h := sum_congr (s₁:=B) rfl (fun b _=>sign_identity s hs b a)
  rw [sum_sub_distrib,←mul_sum,←mul_sum,hd,hs'] at h
  unfold signMass different
  calc _ = (2*((B.filter fun b=>quadraticChar (ZMod p) (b-a)=s).card:ℝ)-((B.erase a).card:ℝ))/B.card := by ring
       _ = _ := by rw [h]

private theorem paley_sum (hp2 : p≠2) (B : Finset (ZMod p)) :
    ∑ a,(∑ b∈B,((quadraticChar (ZMod p) (b-a):ℤ):ℝ))^2≤(p:ℝ)*B.card := by
  let c := fun b a : ZMod p=>((quadraticChar (ZMod p) (b-a):ℤ):ℝ)
  change ∑ a,(∑ b∈B,c b a)^2≤_
  have h (a : ZMod p) : (∑ b∈B,c b a)^2=∑ b∈B,∑ d∈B,c b a*c d a := by rw [pow_two,sum_mul]; simp only [mul_sum]
  simp_rw [h]
  rw [sum_comm]
  have h1 (b : ZMod p) : (∑ a,∑ d∈B,c b a*c d a)≤(p:ℝ) := by
    rw [sum_comm]
    calc _ ≤ ∑ d∈B, (p:ℝ)*(if d=b then 1 else 0) := by
              refine sum_le_sum fun d _=>?_
              rw [show (∑ a,c b a*c d a)=_ from SecondOrder.sum_chi_mul_chi hp2 b d]
              by_cases hbd : b=d
              · subst d; simp
              · simp [hbd,Ne.symm hbd]
         _ ≤ _ := by rw [←mul_sum,sum_ite_eq']; split_ifs <;> simp [Nat.cast_nonneg]
  exact (sum_le_sum fun b _=>h1 b).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])

theorem fibre_paley (hp2 : p≠2) (A B : Finset (ZMod p)) [Nonempty A]
    (hA : (p:ℝ)≤1025*A.card) (hB : (p:ℝ)≤560000*B.card) (s : ℤ) (hs : s=1 ∨ s= -1) :
    (FiniteLaw.uniform A).expect (fun a=>(2*signMass B s a.val-different B a.val)^2)≤(25000*rp p)^2 := by
  have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha : 0<(A.card:ℝ) := by linarith
  have hb : 0<(B.card:ℝ) := by linarith
  let d := fun a : ZMod p=>(∑ b∈B,((quadraticChar (ZMod p) (b-a):ℤ):ℝ))^2
  have hd : (∑ a∈A,d a)≤(p:ℝ)*B.card :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _=>sq_nonneg _)).trans (paley_sum hp2 B)
  have e (a : A) : (2*signMass B s a.val-different B a.val)^2 = d a.val/(B.card:ℝ)^2 := by
    rw [sign_deviation B s hs,div_pow,mul_pow,show (s:ℝ)^2=1 by rcases hs with rfl|rfl <;> norm_num,one_mul]
  rw [FiniteLaw.expect_uniform]
  simp_rw [e]
  rw [←sum_div,Fintype.card_coe,mul_pow,rp_sq]
  have hsum : (∑ a : A,d a.val)=∑ a∈A,d a := sum_attach A d
  rw [hsum]
  have hh := mul_le_mul hA hB hp0.le (by positivity)
  have hratio : (p:ℝ)^2 ≤ 25000^2*(A.card:ℝ)*B.card := by
    nlinarith only [hh,mul_nonneg ha.le hb.le]
  rw [div_le_iff₀ ha,div_le_iff₀ (sq_pos_of_pos hb)]
  apply hd.trans
  apply (mul_le_mul_iff_right₀ hp0).mp
  have hi : (p:ℝ)⁻¹*p=1 := inv_mul_cancel₀ hp0.ne'
  nlinarith only [mul_le_mul_of_nonneg_right hratio hb.le,congrArg (· *((25000:ℝ)^2*(A.card:ℝ)*(B.card:ℝ)^2)) hi]

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
