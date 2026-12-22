module

public import Supplement.PhysicalSelectedRecordMixture

/-! Averaging an arbitrary selected mask over independent alternatives at
each site gives exactly the original sum over partially tagged words.
The density error is consequently charged once for any word subfamily. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.RecordMixture

open Finset
open Classical
set_option maxRecDepth 8192

variable {J T : Type} [Fintype J] [DecidableEq J] [Fintype T]

def fill (c : J → T) (f : J → Bool) (a : J) : Option T := if f a then some (c a) else none

def compatible (c : J → T) (o : J → Option T) := ∀a,o a=none ∨ o a=some (c a)

def mask (o : J → Option T) := fun a => (o a).isSome

omit [Fintype J] [DecidableEq J] [Fintype T] in
private theorem mask_fill (c : J → T) (f : J → Bool) : mask (fill c f)=f := by
  funext a
  cases h : f a <;> simp [mask,fill,h]

omit [Fintype J] [DecidableEq J] [Fintype T] in
private theorem fill_mask (c : J → T) (o : J → Option T) (good : compatible c o) : fill c (mask o)=o := by
  funext a
  rcases good a with h|h <;> simp [fill,mask,h]

private theorem fill_sum (c : J → T) (F : (J → Option T) → ℝ) :
    (∑f,F (fill c f))=∑o∈univ.filter (compatible c),F o := by
  classical
  apply sum_bij (fun f _=>fill c f)
  · intro f _
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro a
    cases h : f a <;> simp [fill,h]
  · intro f _ g _ eq
    exact (mask_fill c f).symm.trans ((congrArg mask eq).trans (mask_fill c g))
  · intro o ho
    exact ⟨mask o,mem_univ _,fill_mask c o (mem_filter.mp ho).2⟩
  · exact fun _ _=>rfl

noncomputable def partialWeight (p : J → T → ℝ) (o : J → Option T) :=
  ∏a,match o a with | none => 1 | some t => p a t

private theorem compatible_probability (p : J → T → ℝ) (one : ∀a,∑t,p a t=1) (o : J → Option T) :
    (∑c∈univ.filter (fun c => compatible c o),∏a,p a (c a))=partialWeight p o := by
  classical
  let w (a : J) (t : T) := if o a=none ∨ o a=some t then p a t else 0
  have local_sum (a : J) : (∑t,w a t)=match o a with | none => 1 | some t => p a t := by
    cases eq : o a with
    | none => simpa only [w,eq,true_or,ite_true] using one a
    | some t => simp [w,eq]
  have joint (c : J → T) : (if compatible c o then ∏a,p a (c a) else 0)=∏a,w a (c a) := by
    by_cases h : compatible c o
    · rw [ite_eq_left h]
      exact prod_congr rfl fun a _ => (ite_eq_left (h a)).symm
    · rw [ite_eq_right h]
      obtain ⟨a,off⟩ := not_forall.mp h
      exact (prod_eq_zero (mem_univ a) (show w a (c a)=0 from ite_eq_right off)).symm
  rw [sum_filter,sum_congr rfl (fun c _ => joint c),←Fintype.prod_sum]
  exact prod_congr rfl (fun a _=>local_sum a)

theorem independent_tags (p : J → T → ℝ) (one : ∀a,∑t,p a t=1) (F : (J → Option T) → ℝ) :
    (∑c,(∏a,p a (c a))*∑f,F (fill c f))=∑o,partialWeight p o*F o := by
  classical
  simp_rw [fill_sum]
  simp only [sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro o _
  rw [←compatible_probability p one o,sum_filter,sum_mul]
  exact sum_congr rfl fun c _ => by split <;> simp_all only [zero_mul]

theorem filtered_tags (p : J → T → ℝ) (one : ∀a,∑t,p a t=1) (P : (J → Option T) → Prop) (F : (J → Option T) → ℝ) :
    (∑c,(∏a,p a (c a))*∑f∈univ.filter (fun f => P (fill c f)),F (fill c f))=
      ∑o∈univ.filter P,partialWeight p o*F o := by
  classical
  simpa only [sum_filter,mul_ite,mul_zero] using independent_tags p one (fun o=>if P o then F o else 0)

theorem filtered_bound (p : J → T → ℝ) (nonneg : ∀a t,0 ≤ p a t) (one : ∀a,∑t,p a t=1)
    (P : (J → Option T) → Prop) (F G : (J → Option T) → ℝ) (A E : ℝ)
    (hs : ∀c,(∑f∈univ.filter (fun f => P (fill c f)),F (fill c f))≤
      A*(∑f∈univ.filter (fun f => P (fill c f)),G (fill c f))+E) :
    (∑o∈univ.filter P,partialWeight p o*F o)≤A*(∑o∈univ.filter P,partialWeight p o*G o)+E := by
  classical
  have total : (∑c : J → T,∏a,p a (c a))=1 := by
    rw [←Fintype.prod_sum];simp only [one,prod_const_one]
  rw [←filtered_tags p one P F,←filtered_tags p one P G]
  refine (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hs c) (prod_nonneg fun a _ => nonneg a (c a))).trans_eq ?_
  simp_rw [mul_add,←mul_assoc _ A]
  simp only [sum_add_distrib,←sum_mul,total,one_mul]
  apply congrArg (·+E)
  simp_rw [mul_comm _ A,mul_assoc]
  rw [mul_sum]

end Sarkozy.RecordInduction.Selected.Repair.RecordMixture
