module

public import Supplement.PhysicalUpperSoftNineGraded
public import Supplement.PhysicalUpperSoftNineVerified

/-! Physical graphs, pinned insertion orders, and exact sums of their two
graded Weil coefficients for both orientations of every softened record. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Sarkozy.Labellings Sarkozy.UpperComparison

def gradedNatA (t : ℕ) := if t≤2 then 0 else (t-3)*2^(t-1)+2
def gradedNatB (t : ℕ) := if t=0 then 0 else 2^(t-1)-1
def charges (s : List (ℕ × ℕ)) : ℕ × ℕ :=
  ((s.map fun t => gradedNatA t.1).sum,(s.map fun t => gradedNatB t.1+2^t.1*t.2).sum)

theorem gradedNatA_cast (t : ℕ) : (gradedNatA t:ℝ)=gradedA t := by
  rcases le_or_gt t 2 with h|h
  · interval_cases t <;> norm_num [gradedNatA,gradedA]
  · have h3 : 3≤t := by omega
    simp [gradedNatA,gradedA,show ¬t≤2 by omega,show t≠0 by omega,Nat.cast_sub h3]

theorem gradedNatB_cast (t : ℕ) : (gradedNatB t:ℝ)=gradedB t := by
  by_cases h : t=0
  · simp [gradedNatB,gradedB,h]
  · have one : 1≤2^(t-1) := Nat.one_le_pow _ _ (by omega)
    simp [gradedNatB,gradedB,h,Nat.cast_sub one]

theorem errorSum_eq (p : ℕ) (s : List (ℕ × ℕ)) :
    errorSum p s = ((charges s).1*Real.sqrt p+(charges s).2)/p := by
  induction s with
  | nil => simp [errorSum,charges]
  | cons t s ih =>
    change (softError p t.1+2^t.1*t.2)/p+errorSum p s=_
    rw [ih,←add_div]
    simp only [charges,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,
      gradedNatA_cast,gradedNatB_cast,softError]
    ring

abbrev Whole := Fin 18

def oriented (flip : Bool) (D : Coeff) : Coeff := fun i j => if flip then -D j i else D i j

def joint (k : Fin 3) (D : Coeff) (v u : Whole) : ℚ :=
  match (finSumFinEquiv.symm v : I ⊕ I), (finSumFinEquiv.symm u : I ⊕ I) with
  | .inl i,.inl j | .inr i,.inr j => old k i j
  | .inl i,.inr j => D i j
  | .inr j,.inl i => -D i j

def pinned : Finset Whole := univ.filter fun v => v.val<9

def halfOrder : Fin 3 → List I
  | 0 => [0,5,6,1,8,3,2,7,4]
  | 1 => [0,7,2,6,1,8,3,4,5]
  | 2 => [0,5,6,2,3,8,1,4,7]

def oldOrder : Fin 3 → List Whole
  | 0 => [9,17,10,14,15,12,11,16,13]
  | 1 => [9,16,11,15,10,17,12,13,14]
  | 2 => [9,14,15,11,12,17,10,13,16]

def newOrder : (k : Fin 3) → Pat (st k) → Bool → List Whole
  | 0,(a,_),flip =>
    if (show Fin 3 from a)=1 then (if flip then [9,14,17,10,15,12,16,11,13] else [9,17,10,14,15,16,11,12,13])
    else (if flip then [17,9,16,11,12,10,15,14,13] else [9,17,12,11,16,10,14,15,13])
  | 1,(a,_),flip =>
    if (show Fin 3 from a)=1 then (if flip then [9,16,11,15,10,17,12,13,14] else [9,10,11,15,16,17,12,13,14])
    else (if flip then [15,16,11,17,9,10,12,13,14] else [9,16,11,15,10,17,12,13,14])
  | 2,_,flip => if flip then [11,12,15,17,9,14,10,13,16] else [12,11,15,14,17,9,13,10,16]

def halfCap (k : Fin 3) : ℕ × ℕ := (0,if k=0 then 88 else 62)
def oldCap (k : Fin 3) : ℕ × ℕ := if k=0 then (40,1165) else (18,696)
def newCap (k : Fin 3) : ℕ × ℕ := ![(48,1201),(60,1194),(12,633)] k

def ValidOrder {V : Type*} [Fintype V] [LinearOrder V] (D : V → V → ℚ) (A : Finset V)
    (l : List V) (cap : ℕ × ℕ) : Prop := l.Nodup ∧ l.toFinset=Aᶜ ∧
    (charges (steps D A l)).1≤cap.1 ∧ (charges (steps D A l)).2≤cap.2

instance {V : Type*} [Fintype V] [LinearOrder V] (D : V → V → ℚ) (A : Finset V)
    (l : List V) (cap : ℕ × ℕ) : Decidable (ValidOrder D A l cap) := by unfold ValidOrder; infer_instance

set_option maxRecDepth 20000 in
theorem half_orders (k : Fin 3) : ValidOrder (old k) ∅ (halfOrder k) (halfCap k) := by
  fin_cases k <;> decide +kernel

set_option maxRecDepth 20000 in
theorem old_orders (k : Fin 3) (flip : Bool) :
    ValidOrder (joint k (oriented flip (old k))) pinned (oldOrder k) (oldCap k) := by
  fin_cases k <;> cases flip <;> decide +kernel

set_option maxRecDepth 20000 in
theorem new_orders (k : Fin 3) (φ : Pat (st k)) (hc : upperFate (ordinary (st k) φ)=.changed) (flip : Bool) :
    ValidOrder (joint k (oriented flip (new φ))) pinned (newOrder k φ flip) (newCap k) := by
  fin_cases k <;> revert φ hc flip <;> decide +kernel

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
