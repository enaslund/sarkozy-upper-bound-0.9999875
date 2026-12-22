module

public import Supplement.SelectedOrdinaryJointTally

/-! The kernel-checked integer Grams equal the actual signed row and arm Gram matrices. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
open Finset Sarkozy.JointRows Sarkozy.JointRows.StarOps

private theorem zero_arm (x : K) (c : Bool) (T : Finset I) (h : ¬T⊆principal x c) : armI x (c,T)=0 := by
  obtain ⟨j,hj,nj⟩:=not_subset.mp h
  have n : basis x c j=0 := by simpa [principal] using nj
  simp only [armI,prod_eq_zero hj n,mul_zero]

private theorem arm_sum (i j : K) (c : Bool) : (∑T∈J,armI i (c,T)*armI j (c,T))=
    ∑T∈commonArms i j c, armI i (c,T)*armI j (c,T) := by
  symm
  apply sum_subset
  · intro T h
    exact mem_sets2.mpr (mem_filter.mp h).2
  intro T h n
  have mem : 2≤T.card := mem_sets2.mp h
  have fail : ¬(T⊆principal i c ∧ T⊆principal j c) := by
    simpa only [commonArms,mem_filter,mem_powerset,subset_inter_iff,mem,and_true] using n
  by_cases a : T⊆principal i c
  · rw [zero_arm j c T (fun b=>fail ⟨a,b⟩),mul_zero]
  · rw [zero_arm i c T a,zero_mul]

theorem edge_gram (i j : K) : Operator.gram univ (fun a b=>edgeR b a) i j=(edgeGram i j:ℝ) := by
  simp only [Operator.gram,edgeGram,edgeR,Int.cast_sum,Int.cast_mul]

theorem arm_gram (i j : K) : Operator.gram armSet armR i j=(armGram i j:ℝ) := by
  simp only [Operator.gram,armSet,sum_product,armR,←Int.cast_mul,←Int.cast_sum,arm_sum,armGram]

theorem singleton_rows : Operator.Rows rowSet univ (fun a b=>edgeR b a) 9216 := by
  intro q i hi
  simp only [edge_gram,←Int.cast_abs,←Int.cast_sum]
  exact_mod_cast edge_tally_doubled q i hi

theorem arm_rows : Operator.Rows rowSet armSet armR 11104 := by
  intro q i hi
  simp only [arm_gram,←Int.cast_abs,←Int.cast_sum]
  exact_mod_cast arm_tally_doubled q i hi

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
