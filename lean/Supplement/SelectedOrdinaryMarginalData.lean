module

public import Supplement.SelectedUpperRowOrdinaryLayerCounts
public import Sarkozy.SecondOrder.OrderedOrthogonality
public import Sarkozy.SecondOrder.StarTrace
public import Sarkozy.SecondOrder.Conditional
public import Sarkozy.SecondOrder.FibreMoments

/-! Exact coefficients of the ordinary folded-minus-matching marginal. A support contains
old middle roots on the left and moving exterior labels on the right. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
open Finset Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.JointRows Sarkozy.SecondOrder

abbrev V := I⊕I
abbrev Key := Finset V
def N (d : Bool) (j : I) : Key := (pinNY pinSign j).disjSum (pinNY (matrix d) j)
def sig (d : Bool) (j : I) : V→ℤ := Sum.elim (fun i=>pinSign i j) (fun i=>matrix d i j)
def term (d : Bool) (j : I) (T : Key) : ℤ := ∏i∈T,sig d j i
def weight (T : Key) : ℤ := ∑j,(term true j T-term false j T)
def allTerms : Finset Key := (univ:Finset Bool).biUnion fun d=>(univ:Finset I).biUnion fun j=>(N d j).powerset
def active : Finset Key := allTerms.filter fun T=>T.toRight.Nonempty ∧ 3≤T.card
def pivot (T : Key) : I := if h:T.toRight.Nonempty then T.toRight.max' h else 0
def group (i : I) : Finset Key := active.filter fun T=>pivot T=i
def squarePrice (i : I) : ℤ := ∑T∈group i,weight T^2

theorem subset_all (d : Bool) (j : I) : (N d j).powerset⊆allTerms := by
  intro t h;exact mem_biUnion.mpr ⟨d,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,h⟩⟩

theorem term_zero {d : Bool} {j : I} {T : Key} (h : ¬T⊆N d j) : term d j T=0 := by
  obtain ⟨k,m,n⟩:=not_subset.mp h
  apply prod_eq_zero m
  cases k with
  | inl i => simpa only [sig,Sum.elim_inl,N,inl_mem_disjSum,pinNY,mem_filter,mem_univ,true_and,not_not] using n
  | inr i => simpa only [sig,Sum.elim_inr,N,inr_mem_disjSum,pinNY,mem_filter,mem_univ,true_and,not_not] using n

theorem pivot_mem {i : I} {T : Key} (h : T∈group i) : Sum.inr i∈T := by
  obtain ⟨a,e⟩:=mem_filter.mp h
  have ne := (mem_filter.mp a).2.1
  simp only [pivot,dite_eq_left ne] at e
  exact mem_toRight.mp (e ▸ T.toRight.max'_mem ne)

theorem le_pivot {i : I} {T : Key} (h : T∈group i) {j : I} (m : Sum.inr j∈T) : j ≤ i := by
  obtain ⟨a,e⟩:=mem_filter.mp h
  have ne := (mem_filter.mp a).2.1
  simp only [pivot,dite_eq_left ne] at e
  exact e ▸ T.toRight.le_max' j (mem_toRight.mpr m)

theorem active_card {T : Key} (h : T∈active) : 3≤T.card ∧ T.card≤10 := by
  obtain ⟨a,_,size⟩:=mem_filter.mp h
  obtain ⟨d,_,jmem⟩:=mem_biUnion.mp a
  obtain ⟨j,_,hsub⟩:=mem_biUnion.mp jmem
  refine ⟨size,(card_le_card (mem_powerset.mp hsub)).trans ?_⟩
  have eq : ∀ d j,(N d j).card≤10 := by decide +kernel
  exact eq d j

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
