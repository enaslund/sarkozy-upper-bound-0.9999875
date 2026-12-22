module

public import Supplement.SelectedOrdinaryPrincipalData
public import Supplement.SelectedOrdinaryMarginalGram

/-! Square and absolute masses of the exterior-support coefficients. Grouping
by the exterior support is compatible with the exact 26,712-term variance. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
open Finset Sarkozy.JointRows Sarkozy.ExtractionK
set_option maxRecDepth 20000

def supports : Finset (Finset I) := univ.erase ∅
def old (j : I) := pinNY pinSign j
def cols (d : Bool) (j : I) := pinNY (matrix d) j
def oldSets := (univ:Finset I).biUnion fun j=>(old j).powerset
def leafSets := (univ:Finset Bool).biUnion fun d=>(univ:Finset I).biUnion fun j=>(cols d j).powerset
def activePins (T : Finset I) := oldSets.filter fun U=>3≤U.card+T.card
def pinSignProd (j : I) (U : Finset I) : ℤ := ∏i∈U,pinSign i j
def weight (T U : Finset I) : ℤ := Marginal.weight (U.disjSum T)
def absMass (T : Finset I) : ℤ := ∑j,|alpha T j|
def squareMass (T : Finset I) : ℤ := ∑U∈activePins T,weight T U^2
def pinMass (T : Finset I) : ℤ := ∑U∈activePins T,|weight T U|

theorem weight_eq (T U : Finset I) : weight T U=∑j,alpha T j*pinSignProd j U := by
  simp only [weight,Marginal.weight,Marginal.term,prod_disjSum,Marginal.sig,Sum.elim_inl,Sum.elim_inr,alpha,pinSignProd]
  apply sum_congr rfl;intro j _;ring

theorem subset_old {j : I} {U : Finset I} (nz : pinSignProd j U≠0) : U⊆old j := by
  intro i hi
  by_contra no
  have z : pinSign i j=0 := by simpa [old,pinNY] using no
  exact nz (prod_eq_zero hi z)

theorem old_card : ∀j,(old j).card=4 := by decide +kernel

theorem card_pins {T U : Finset I} (h : U∈activePins T) : U.card≤4 ∧ 3≤U.card+T.card := by
  obtain ⟨hU,lo⟩ := mem_filter.mp h
  obtain ⟨j,_,mem⟩:=mem_biUnion.mp hU
  exact ⟨(card_le_card (mem_powerset.mp mem)).trans_eq (old_card j),lo⟩

theorem weight_active {T U : Finset I} (T0 : T.Nonempty) (hU : U∈activePins T) (nz : weight T U≠0) :
    U.disjSum T∈Marginal.active := by
  apply mem_filter.mpr
  refine ⟨?_,by simpa only [toRight_disjSum] using T0,by simpa only [card_disjSum] using (card_pins hU).2⟩
  by_contra no
  have none (d : Bool) (j : I) : ¬U.disjSum T⊆Marginal.N d j :=
    fun h=>no (Marginal.subset_all d j (mem_powerset.mpr h))
  apply nz
  unfold weight Marginal.weight
  apply sum_eq_zero;intro j _;rw [Marginal.term_zero (none true j),Marginal.term_zero (none false j),sub_self]

private theorem trim {X Y : Type*} [DecidableEq X] [DecidableEq Y] (A : Finset X) (B : Finset Y)
    (key : X→Y) (inj : Function.Injective key) (f : Y→ℤ) (cover : ∀x∈A,f (key x)≠0 → key x∈B) :
    ∑x∈A,f (key x)^2≤∑y∈B,f y^2 := by
  let G := A.filter fun x=>f (key x)≠0
  have filt : (∑x∈G,f (key x)^2)=∑x∈A,f (key x)^2 := by
    apply sum_subset (filter_subset ..)
    intro x h no
    have z : f (key x)=0 := by
      by_contra n
      exact no (mem_filter.mpr ⟨h,n⟩)
    rw [z];norm_num
  rw [←filt]
  exact sum_le_sum_of_injOn key (Set.injOn_of_injective inj) (image_subset_iff.mpr (fun x m=>
    cover x (mem_filter.mp m).1 (mem_filter.mp m).2)) (fun _ _=>le_rfl) (fun _ _ _=>sq_nonneg _)

set_option linter.constructorNameAsVariable false in
theorem total_square : ∑T∈supports,squareMass T≤26712 := by
  let Ps := supports.sigma activePins
  let K (a : Σ _T:Finset I,Finset I) := a.2.disjSum a.1
  have eq : ∑T∈supports,squareMass T=∑a∈Ps,Marginal.weight (K a)^2 := by
    unfold Ps K squareMass;rw [sum_sigma];rfl
  rw [eq,←Marginal.total_square]
  refine trim Ps Marginal.active K ?_ Marginal.weight ?_
  · rintro ⟨T,U⟩ ⟨T',U'⟩ h
    obtain ⟨rfl,rfl⟩:=disjSum_inj.mp h
    rfl
  · intro x h nz
    dsimp only [Ps] at h
    rw [mem_sigma] at h
    have hT : x.1≠∅ := by simpa only [supports,mem_erase,mem_univ,and_true] using h.1
    exact weight_active (nonempty_iff_ne_empty.mpr hT) h.2 nz

theorem absMass_nonneg (T : Finset I) : 0≤absMass T := sum_nonneg fun _ _=>abs_nonneg _
theorem squareMass_nonneg (T : Finset I) : 0 ≤ squareMass T := sum_nonneg fun _ _=>sq_nonneg _
theorem pinMass_nonneg (T : Finset I) : 0≤pinMass T := sum_nonneg fun _ _=>abs_nonneg _

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
