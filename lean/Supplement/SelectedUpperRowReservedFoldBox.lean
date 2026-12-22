module

public import Supplement.SelectedUpperRowReservedFoldProduct

/-! On a fixed outer triple, the other triple consists of two independent
pinned neighbour draws and one independent unrestricted spectator. Seven
cross equalities remain possible, alongside three internal equalities. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.FoldProduct
open Finset Sarkozy.PartVLaws
open Sarkozy.JointRows.StarOps (expect_finset_sum)
variable {T : Type} [Fintype T] [DecidableEq T]

open Classical in
noncomputable def mark (P : Prop) : ℝ := if P then 1 else 0
@[simp] theorem mark_true : mark True=1 := by simp [mark]
@[simp] theorem mark_false : mark False=0 := by simp [mark]
theorem mark_nonneg (P : Prop) : 0≤ mark P := by classical unfold mark; split <;> norm_num
theorem mark_or (P Q : Prop) : mark (P∨Q)≤ mark P+mark Q := by
  classical by_cases h : P <;> by_cases g : Q <;> simp [mark,h,g]
theorem mark_exists {I : Type*} [Fintype I] (P : I→Prop) : mark (∃ i,P i)≤∑ i,mark (P i) := by
  classical by_cases h : ∃ i,P i
  · obtain ⟨i,hi⟩ := h; rw [show mark (∃ i,P i)=1 by simp [mark,show ∃ i,P i from ⟨i,hi⟩]]
    exact (le_of_eq (show 1=mark (P i) by simp [mark,hi])).trans (single_le_sum (fun j _=>mark_nonneg (P j)) (mem_univ i))
  · simp [mark,not_exists.mp h]

def tripleEquiv : T×T×T≃Tri T where
  toFun q := ![q.1,q.2.1,q.2.2]
  invFun x := (x 0,x 1,x 2)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl
noncomputable def box (a b c : FiniteLaw T) := (a.product (b.product c)).map tripleEquiv

theorem box_weight (a b c : FiniteLaw T) (y : Tri T) : (box a b c).weight y=a.weight (y 0)*(b.weight (y 1)*c.weight (y 2)) := by
  rw [box,map_equiv_weight]; rfl

theorem box_expect (a b c : FiniteLaw T) (f : Tri T→ℝ) :
    (box a b c).expect f=a.expect (fun u=>b.expect (fun v=>c.expect (fun w=>f ![u,v,w]))) := by
  rw [box,FiniteLaw.expect_map]; simp only [FiniteLaw.expect_product]; rfl

theorem expect_mark (a : FiniteLaw T) (t : T) : a.expect (fun v=>mark (v=t))=a.weight t := by
  classical simp [mark,FiniteLaw.expect,mul_ite]

def crossIndices : Fin 7→Fin 3×Fin 3 := ![(0,0),(1,0),(0,1),(1,1),(2,1),(1,2),(2,2)]
def crossBad (x y : Tri T) := ∃ i,y (crossIndices i).2=x (crossIndices i).1
def insideIndices : Fin 3→Fin 3×Fin 3 := ![(0,1),(0,2),(1,2)]
def insideBad (y : Tri T) := ∃ i,y (insideIndices i).2=y (insideIndices i).1

omit [Fintype T] [DecidableEq T] in
theorem inside_iff (y : Tri T) : insideBad y ↔ ¬Function.Injective y := by
  constructor
  · rintro ⟨i,hi⟩ inj; have eq := inj hi; fin_cases i <;> contradiction
  · intro h; by_contra n; apply h; intro i j eq
    fin_cases i <;> fin_cases j <;> first | rfl | exact (n ⟨0,eq⟩).elim | exact (n ⟨1,eq⟩).elim | exact (n ⟨2,eq⟩).elim | exact (n ⟨0,eq.symm⟩).elim | exact (n ⟨1,eq.symm⟩).elim | exact (n ⟨2,eq.symm⟩).elim

omit [Fintype T] [DecidableEq T] in
theorem cross_iff (x y : Tri T) (h02 : x 0≠y 2) (h20 : y 0≠x 2) :
    ¬crossBad x y ↔ ∀ i j,x i≠y j := by
  constructor
  · intro h i j eq
    fin_cases i <;> fin_cases j <;> first | exact h02 eq | exact h20 eq.symm | exact h ⟨0,eq.symm⟩ | exact h ⟨1,eq.symm⟩ | exact h ⟨2,eq.symm⟩ | exact h ⟨3,eq.symm⟩ | exact h ⟨4,eq.symm⟩ | exact h ⟨5,eq.symm⟩ | exact h ⟨6,eq.symm⟩
  · intro h ⟨i,hi⟩; exact h _ _ hi.symm

theorem box_cross (a b c : FiniteLaw T) (x : Tri T) {A B C : ℝ} (ha : ∀ t,a.weight t≤A) (hb : ∀ t,b.weight t≤B) (hc : ∀ t,c.weight t≤C) :
    (box a b c).expect (fun y=>mark (crossBad x y)) ≤ 2*A+3*B+2*C := by
  let D := box a b c
  let P := fun i (y : Tri T) => mark (y (crossIndices i).2=x (crossIndices i).1)
  let caps : Fin 7→ℝ := ![A,A,B,B,B,C,C]
  have term (i : Fin 7) : D.expect (P i)≤caps i := by
    simp only [D,box_expect,P]
    fin_cases i <;> dsimp [crossIndices,caps] <;> simp only [FiniteLaw.expect_const,expect_mark] <;> first | apply ha | apply hb | apply hc
  apply (D.expect_mono (fun y=>mark_exists (fun i=>y (crossIndices i).2=x (crossIndices i).1))).trans
  change D.expect (fun y=>∑ i,P i y)≤_
  rw [expect_finset_sum]
  apply (sum_le_sum (fun i _=>term i)).trans_eq
  norm_num [caps,Fin.sum_univ_succ]; ring

theorem box_inside (a b c : FiniteLaw T) {k : ℝ} (hb : ∀ t,b.weight t≤k) (hc : ∀ t,c.weight t≤k) :
    (box a b c).expect (fun y=>mark (insideBad y)) ≤ 3*k := by
  let D := box a b c
  let P := fun i (y : Tri T) => mark (y (insideIndices i).2=y (insideIndices i).1)
  have term (i : Fin 3) : D.expect (P i)≤k := by
    simp only [D,box_expect,P]
    fin_cases i <;> dsimp [insideIndices] <;> simp only [FiniteLaw.expect_const,expect_mark] <;>
      apply FiniteLaw.expect_le_const <;> intro u <;> first | apply hb | apply hc
  apply (D.expect_mono (fun y=>mark_exists (fun i=>y (insideIndices i).2=y (insideIndices i).1))).trans
  change D.expect (fun y=>∑ i,P i y)≤_
  rw [expect_finset_sum]
  apply (sum_le_sum (fun i _=>term i)).trans_eq; simp

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.FoldProduct
