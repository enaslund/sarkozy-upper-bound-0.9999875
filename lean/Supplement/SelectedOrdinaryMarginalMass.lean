module

public import Supplement.SelectedOrdinaryMarginalGram

/-! At a pivot the physical column has one prescribed exterior label. Only six folded
and four matching columns are incident with that label. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
open Finset Sarkozy.JointRows

def lane (i : I) (d : Bool) := (univ:Finset I).filter fun j=>Sum.inr i∈N d j

theorem degree (d : Bool) (j : I) : (N d j).card=if d then 10 else 8 := by
  have old : (Sarkozy.ExtractionK.pinNY pinSign j).card=4 := degrees false j
  rw [N,card_disjSum,old,degrees];cases d <;> decide

set_option maxHeartbeats 0 in
theorem lanes : ∀i d,(lane i d).card=(if d then 6 else 4) := by decide +kernel

theorem column_pivot (i : I) (d : Bool) (j : I) :
    (∑T∈group i,|term d j T|) ≤ if j∈lane i d then (if d then (512:ℤ) else 128) else 0 := by
  classical
  let U := N d j
  let v : V := .inr i
  let J := U.powerset.filter fun T=>v∈T
  have max (T : Key) (m : T∈group i) : |term d j T| ≤ if T∈J then 1 else 0 := by
    by_cases t : T∈J
    · rw [ite_eq_left t];exact term_abs d j T
    · have fail : ¬T⊆N d j := fun sub=>t (mem_filter.mpr ⟨mem_powerset.mpr sub,pivot_mem m⟩)
      rw [ite_eq_right t,term_zero fail,abs_zero]
  have h : (∑T∈group i,|term d j T|)≤(J.card:ℤ) := by
    apply (sum_le_sum max).trans
    rw [sum_ite_mem,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast card_le_card (inter_subset_right (s₁:=group i) (s₂:=J))
  by_cases jinc : j∈lane i d
  · rw [ite_eq_left jinc]
    have inc : v∈U := (mem_filter.mp jinc).2
    have sub : J⊆(U.erase v).powerset.image (insert v) := by
      intro T m
      obtain ⟨a,c⟩:=mem_filter.mp m
      exact mem_image.mpr ⟨T.erase v,mem_powerset.mpr (erase_subset_erase _ (mem_powerset.mp a)),insert_erase c⟩
    have card := (card_le_card sub).trans card_image_le
    rw [card_powerset,card_erase_of_mem inc] at card
    have du : U.card=if d then 10 else 8 := degree d j
    rw [du] at card
    apply h.trans
    cases d <;> exact_mod_cast card
  · rw [ite_eq_right jinc]
    have out : v∉U := fun u=>jinc (mem_filter.mpr ⟨mem_univ _,u⟩)
    have nil : J=∅ := eq_empty_iff_forall_notMem.mpr fun T m=>out ((mem_powerset.mp (mem_filter.mp m).1) (mem_filter.mp m).2)
    simpa only [nil,card_empty,Nat.cast_zero] using h

theorem pivot_l1 (i : I) : (∑T∈group i,|weight T|)≤3584 := by
  have per (d : Bool) : (∑j,∑T∈group i,|term d j T|) ≤ if d then (3072:ℤ) else 512 := by
    apply (sum_le_sum (fun j _=>column_pivot i d j)).trans
    rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,lanes]
    cases d <;> decide
  have pt (T : Key) : |weight T| ≤ ∑j,(|term true j T|+|term false j T|) :=
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _=>abs_sub ..)
  apply (sum_le_sum (fun T _=>pt T)).trans
  rw [sum_comm]
  simp_rw [sum_add_distrib]
  have f := per true
  have e := per false
  norm_num only [ite_true,Bool.false_eq_true,ite_false] at f e
  linarith only [f,e]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
