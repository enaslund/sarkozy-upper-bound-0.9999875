module

public import Supplement.SelectedUpperRowLayerJointGram
public import Supplement.SelectedUpperRowLayerJointPaley

/-! The weighted Gram of the two copies of the signed six-site arms.
Only the cubic arms use the 0.500004 decay gain. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
open Finset Matrix Sarkozy.JointRows Sarkozy.JointRows.StarOps

abbrev Arms := J ⊕ J
def armSet : Arms→Finset I := Sum.elim Subtype.val Subtype.val
noncomputable def setWeight (S : Finset I) : ℝ := if S.card=3 then (w:ℝ) else 1
noncomputable def weight (c : Arms) : ℝ := setWeight (armSet c)
noncomputable def A (i : Fin 12) (c : Arms) : ℝ := jointA DE D J (index.symm i) c
noncomputable def G : Matrix (Fin 12) (Fin 12) ℝ := Matrix.of fun i j=>(gram i j:ℝ)

theorem weight_pos (c : Arms) : 0<weight c := by unfold weight setWeight;split <;> norm_num [w]
theorem gram_matrix (i j : Fin 12) : G i j = ∑c : Arms,weight c^2*(A i c*A j c) := by
  let U := index.symm i
  let V := index.symm j
  let z := fun (r : Bool) (s : Finset I) => armGraph r U s*armGraph r V s
  have h := gram_eq U V
  change val G2 (index (index.symm i)) (index (index.symm j))=_ ∧ val G3 (index (index.symm i)) (index (index.symm j))=_ at h
  simp only [Equiv.apply_symm_apply] at h
  have g (d : ℕ) : (gGraph d U V:ℝ) = ∑s∈J,if s.card=d then (z false s:ℝ)+(z true s:ℝ) else 0 := by
    simp only [gGraph,sum_filter,Int.cast_sum,apply_ite (Int.cast : ℤ→ℝ),Int.cast_add,Int.cast_zero,z]
  have ae (s : J) : (z false s:ℝ)=A i (.inl s)*A j (.inl s) := by
    simp only [z,Int.cast_mul,A,(arm_real _ _).1,U,V]
  have be (s : J) : (z true s:ℝ)=A i (.inr s)*A j (.inr s) := by
    simp only [z,Int.cast_mul,A,(arm_real _ _).2,U,V]
  change (gram i j:ℝ)=_
  simp only [gram,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_intCast,h.1,h.2,g,Fintype.sum_sum_type]
  simp_rw [←ae,←be,weight,armSet,Sum.elim_inl,Sum.elim_inr]
  have sums (r : Bool) : (∑s : J,setWeight s^2*(z r s:ℝ))=∑s∈J,setWeight s^2*(z r s:ℝ) :=
    Finset.sum_coe_sort J (fun s=>setWeight s^2*(z r s:ℝ))
  rw [sums,sums,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro s hs
  have h2 : 2 ≤ s.card := mem_sets2.mp hs
  unfold setWeight
  by_cases e : s.card=2
  · simp [e]
  by_cases f : s.card=3
  · simp [f];ring
  have hz := higher_zero U s hs (by omega)
  simp [e,f,z,hz.1,hz.2]

theorem gram_quadratic (y : Fin 12→ℝ) :
    y ⬝ᵥ (G *ᵥ y) = ∑c : Arms,weight c^2*(∑i,A i c*y i)^2 := by
  calc
    _ = ∑i,∑j,∑c : Arms,y i*((weight c^2*(A i c*A j c))*y j) := by
      simp only [dotProduct,mulVec,gram_matrix,sum_mul,mul_sum]
    _ = ∑i,∑c : Arms,∑j,y i*((weight c^2*(A i c*A j c))*y j) :=
      sum_congr rfl fun _ _=>sum_comm
    _ = ∑c : Arms,∑i,∑j,y i*((weight c^2*(A i c*A j c))*y j) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro c _
      simp only [pow_two,sum_mul,mul_sum]
      exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>by ring

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
