module

public import Supplement.FourCycleIncidenceEval

/-! The constant eigenvalue of the projective four-cycle matrix. A distinct
pair gives a balanced projective character row, vanishing at exactly its two
roots. Removing the diagonal from its tensor square leaves −(p−1). -/
@[expose] public section
namespace Sarkozy.DLK.Incidence
open Finset Sarkozy.Target
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

variable {p : ℕ} [Fact p.Prime]
local notation "χ" => quadraticChar (ZMod p)

private def pairChar (a b y : Point p) : ℤ := χ (det y a) * χ (det y b)

private theorem row_zero (h2 : p≠2) (a b : Point p) (ab : a≠b) :
    ∑ y,pairChar a b y=0 := by
  have hp : ringChar (ZMod p)≠2 := by simpa only [ZMod.ringChar_zmod_n] using h2
  rw [Fintype.sum_option]
  cases a with
  | none =>
    cases b with
    | none => exact (ab rfl).elim
    | some b =>
      simp only [pairChar,det,wedge,projRep,mul_zero,mul_one,one_mul,zero_mul,sub_zero,zero_sub,sub_self,quadraticChar_zero,map_one,zero_add]
      rw [←mul_sum,Sarkozy.TraceMixing.sum_chi_shift hp b,mul_zero]
  | some a =>
    cases b with
    | none =>
      simp only [pairChar,det,wedge,projRep,mul_zero,mul_one,one_mul,zero_mul,sub_zero,zero_sub,sub_self,quadraticChar_zero,map_one,zero_add]
      rw [←sum_mul,Sarkozy.TraceMixing.sum_chi_shift hp a,zero_mul]
    | some b =>
      have ne : a≠b := fun e=>ab (congrArg some e)
      simp only [pairChar,det,wedge,projRep,mul_one,one_mul,zero_mul,sub_zero,map_one]
      rw [Sarkozy.TraceMixing.sum_chi_mul_chi hp,ite_eq_right ne];norm_num

private theorem row_square (a b : Point p) (ab : a≠b) :
    (∑ y,(pairChar a b y)^2)=(p:ℤ)-1 := by
  have v (y : Point p) : (pairChar a b y)^2=1-(if y=a then (1:ℤ) else 0)-(if y=b then 1 else 0) := by
    by_cases ya : y=a
    · subst y;simp [pairChar,ab]
    by_cases yb : y=b
    · subst y;simp [pairChar,ab.symm]
    simp only [pairChar,mul_pow,quadraticChar_sq_one (det_ne ya),quadraticChar_sq_one (det_ne yb),ite_eq_right ya,ite_eq_right yb]
    norm_num
  simp_rw [v,sum_sub_distrib]
  simp [Fintype.card_option,ZMod.card]

private theorem row_distinct (h2 : p≠2) (a b : Point p) (ab : a≠b) :
    (∑ z : ↥(distinctPairs p), fourCycleMatrix p (a,b) z.val) = -((p:ℤ)-1) := by
  let u := pairChar a b
  have entry (z : Point p × Point p) : fourCycleMatrix p (a,b) z=u z.1*u z.2 := by
    simp only [fourCycleMatrix,u,pairChar,det,map_mul]
  rw [sum_coe_sort]
  simp_rw [entry]
  unfold distinctPairs
  rw [sum_filter,Fintype.sum_prod_type]
  have off (x y : Point p) : (if x ≠ y then u x*u y else 0)=u x*u y-(if y=x then (u x)^2 else 0) := by
    by_cases e : x=y
    · subst y;simp [sq]
    · simp [e,Ne.symm e]
  simp_rw [off,sum_sub_distrib,←mul_sum]
  have su : ∑ x,u x=0 := row_zero h2 a b ab
  have ss : (∑ x,(u x)^2)=(p:ℤ)-1 := row_square a b ab
  simp only [su,mul_zero,sum_const_zero,sum_ite_eq',mem_univ,ite_true,zero_sub,ss]

theorem fourCycle_row_sum (h2 : p≠2) (x : ↥(distinctPairs p)) :
    (∑ z : ↥(distinctPairs p),(fourCycleMatrix p x.val z.val : ℝ)) = -((p:ℝ)-1) := by
  have ab : x.val.1≠x.val.2 := (mem_filter.mp x.property).2
  exact_mod_cast row_distinct h2 x.val.1 x.val.2 ab

end Sarkozy.DLK.Incidence
