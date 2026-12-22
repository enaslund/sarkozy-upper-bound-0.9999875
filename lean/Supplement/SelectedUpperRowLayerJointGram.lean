module

public import Supplement.SelectedUpperRowLayerJointPotentialData

/-! Bind the integer phase and arm Gram data to the two physical cross graphs.
The second three-cycle has the manuscript's order 1,5,3. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
open Finset Matrix Sarkozy.JointRows Sarkozy.JointRows.StarOps

def index : I ⊕ I ≃ Fin 12 := (Equiv.sumCongr order order).trans finSumFinEquiv

def zGraph : I ⊕ I → I ⊕ I → ℤ :=
  Sum.elim (fun i=>Sum.elim (mcoeff i) (coeff i))
    (fun i=>Sum.elim (fun j=> -coeff j i) (mcoeff i))

def armGraph (side : Bool) : I ⊕ I → Finset I → ℤ :=
  if side then Sum.elim (armR coeff) (armR mcoeff) else Sum.elim (armR mcoeff) (armC coeff)

def gGraph (degree : ℕ) (i j : I⊕I) : ℤ :=
  ∑S∈J.filter (fun S=>S.card=degree),
    (armGraph false i S*armGraph false j S+armGraph true i S*armGraph true j S)

theorem z_eq (i j : I⊕I) : val Z (index i) (index j)=zGraph i j :=
  (by decide +kernel : ∀i j,val Z (index i) (index j)=zGraph i j) i j

theorem z_real (i j : I⊕I) : (val Z (index i) (index j):ℝ) = jointZ DE D i j := by
  rw [z_eq]
  rcases i with i|i <;> rcases j with j|j <;> simp [zGraph,jointZ,DE,D]

theorem arm_real (i : I⊕I) (s : J) :
    (armGraph false i s:ℝ)=jointA DE D J i (.inl s) ∧ (armGraph true i s:ℝ)=jointA DE D J i (.inr s) := by
  rcases i with i|i <;> simp [armGraph,jointA,armR,armC,coefA,coefB,DE,D]

theorem higher_zero : ∀i S,S∈J → 3<S.card → armGraph false i S=0 ∧ armGraph true i S=0 := by decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem gram_0 : ∀ j : Fin 12, val G2 0 j = gGraph 2 (index.symm 0) (index.symm j) ∧ val G3 0 j = gGraph 3 (index.symm 0) (index.symm j) := by decide +kernel
private theorem gram_1 : ∀ j : Fin 12, val G2 1 j = gGraph 2 (index.symm 1) (index.symm j) ∧ val G3 1 j = gGraph 3 (index.symm 1) (index.symm j) := by decide +kernel
private theorem gram_2 : ∀ j : Fin 12, val G2 2 j = gGraph 2 (index.symm 2) (index.symm j) ∧ val G3 2 j = gGraph 3 (index.symm 2) (index.symm j) := by decide +kernel
private theorem gram_3 : ∀ j : Fin 12, val G2 3 j = gGraph 2 (index.symm 3) (index.symm j) ∧ val G3 3 j = gGraph 3 (index.symm 3) (index.symm j) := by decide +kernel
private theorem gram_4 : ∀ j : Fin 12, val G2 4 j = gGraph 2 (index.symm 4) (index.symm j) ∧ val G3 4 j = gGraph 3 (index.symm 4) (index.symm j) := by decide +kernel
private theorem gram_5 : ∀ j : Fin 12, val G2 5 j = gGraph 2 (index.symm 5) (index.symm j) ∧ val G3 5 j = gGraph 3 (index.symm 5) (index.symm j) := by decide +kernel
private theorem gram_6 : ∀ j : Fin 12, val G2 6 j = gGraph 2 (index.symm 6) (index.symm j) ∧ val G3 6 j = gGraph 3 (index.symm 6) (index.symm j) := by decide +kernel
private theorem gram_7 : ∀ j : Fin 12, val G2 7 j = gGraph 2 (index.symm 7) (index.symm j) ∧ val G3 7 j = gGraph 3 (index.symm 7) (index.symm j) := by decide +kernel
private theorem gram_8 : ∀ j : Fin 12, val G2 8 j = gGraph 2 (index.symm 8) (index.symm j) ∧ val G3 8 j = gGraph 3 (index.symm 8) (index.symm j) := by decide +kernel
private theorem gram_9 : ∀ j : Fin 12, val G2 9 j = gGraph 2 (index.symm 9) (index.symm j) ∧ val G3 9 j = gGraph 3 (index.symm 9) (index.symm j) := by decide +kernel
private theorem gram_10 : ∀ j : Fin 12, val G2 10 j = gGraph 2 (index.symm 10) (index.symm j) ∧ val G3 10 j = gGraph 3 (index.symm 10) (index.symm j) := by decide +kernel
private theorem gram_11 : ∀ j : Fin 12, val G2 11 j = gGraph 2 (index.symm 11) (index.symm j) ∧ val G3 11 j = gGraph 3 (index.symm 11) (index.symm j) := by decide +kernel

theorem gram_eq (i j : I⊕I) : val G2 (index i) (index j)=gGraph 2 i j ∧ val G3 (index i) (index j)=gGraph 3 i j := by
  have t (a b : Fin 12) : val G2 a b=gGraph 2 (index.symm a) (index.symm b) ∧ val G3 a b=gGraph 3 (index.symm a) (index.symm b) := by
    fin_cases a <;> first | exact gram_0 b | exact gram_1 b | exact gram_2 b | exact gram_3 b | exact gram_4 b | exact gram_5 b | exact gram_6 b | exact gram_7 b | exact gram_8 b | exact gram_9 b | exact gram_10 b | exact gram_11 b
  simpa only [Equiv.symm_apply_apply] using t (index i) (index j)

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
