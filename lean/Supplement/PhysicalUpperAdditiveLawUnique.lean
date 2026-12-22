module

public import Supplement.PhysicalUpperInvariantCoupling
public import Sarkozy.PartVLaws.RowDatum

/-! The joint law of an additive repair is uniquely determined by the raw
law and its two target marginals. This permits improved potential estimates
to be used on the very same emitted law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.LE
open Finset Sarkozy.F7Repair Sarkozy.PartVLaws

theorem additive_law_unique {X Y : Type*} [Fintype X] [Fintype Y]
    (ν Q R : FiniteLaw (X × Y)) (f : X → ℝ) (g : Y → ℝ)
    (eq : ∀ x y,Q.weight (x,y)-R.weight (x,y)=ν.weight (x,y)*(f x+g y))
    (left : ∀ x,mX Q x=mX R x) (right : ∀ y,mY Q y=mY R y) : Q=R := by
  let d := fun x y => Q.weight (x,y)-R.weight (x,y)
  have rows x : ∑ y,d x y=0 := by simpa only [d,sum_sub_distrib,sub_eq_zero,mX] using left x
  have cols y : ∑ x,d x y=0 := by simpa only [d,sum_sub_distrib,sub_eq_zero,mY] using right y
  have zero : ∑ x,∑ y,ν.weight (x,y)*(f x+g y)^2=0 := by
    have term x y : ν.weight (x,y)*(f x+g y)^2=f x*d x y+g y*d x y := by
      change _=f x*(_-_)+g y*(_-_)
      rw [eq]
      ring
    simp only [term,sum_add_distrib]
    rw [show (∑ x,∑ y,g y*d x y)=(∑ y,∑ x,g y*d x y) by exact sum_comm]
    simp only [←mul_sum,rows,cols,mul_zero,sum_const_zero,add_zero]
  have nn x y : 0≤ν.weight (x,y)*(f x+g y)^2 := mul_nonneg (ν.nonneg _) (sq_nonneg _)
  apply law_ext
  rintro ⟨x,y⟩
  apply sub_eq_zero.mp
  rw [eq]
  have line := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => nn i j)).mp zero x (mem_univ x)
  have val := (sum_eq_zero_iff_of_nonneg (fun j _ => nn x j)).mp line y (mem_univ y)
  rcases mul_eq_zero.mp val with a|b
  · rw [a,zero_mul]
  · rw [sq_eq_zero_iff.mp b,mul_zero]

theorem InvariantCoupling.law_unique {X : Type*} [Fintype X] {ν : FiniteLaw (X × X)} {m : FiniteLaw X}
    {C D : ℝ} (P : InvariantCoupling ν m C) (Q : InvariantCoupling ν m D) : P.law=Q.law := by
  obtain ⟨f,g,_,_,p⟩ := P.additive
  obtain ⟨h,k,_,_,q⟩ := Q.additive
  apply additive_law_unique ν P.law Q.law (fun x => f x-h x) (fun y => g y-k y)
    _ (fun x => (P.left x).trans (Q.left x).symm) (fun y => (P.right y).trans (Q.right y).symm)
  intro x y
  rw [p,q]
  ring

end Sarkozy.RecordInduction.UpperRepair.LE
