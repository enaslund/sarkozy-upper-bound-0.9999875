module

public import Supplement.SelectedUpperRowPathData
public import Supplement.SelectedUpperRowPathFrame
public import Sarkozy.MiddleRecords.CollisionMatrix

/-! Weighted Schur tests for the exact singleton and arm matrix of the path and matching. -/
@[expose] public section
open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
open Finset Sarkozy.JointRows Sarkozy.JointRows.StarOps
abbrev Arm := ↥(sets2 (Fin 3))
abbrev Key := Fin 3 ⊕ Arm
def cap (i : Fin 3) : ℚ := if i=1 then 1001/1000 else 1415/1000
def armCap : ℚ := 1415/1000
def scale : Key→ℚ := Sum.elim cap (fun _=>armCap)
def entryCoeff (s : Bool) : Key→Key→ℤ
  | .inl i,.inl j => sign s i j
  | .inl i,.inr T => ∏ j∈T.val,sign s i j
  | .inr T,.inl j => ∏ i∈T.val,sign s i j
  | .inr _,.inr _ => 0
def lift (s : Bool) (i j : Key) : ℚ := scale i*scale j*|(entryCoeff s i j:ℚ)|
def both (jnt : Bool) : (Key⊕Key)→(Key⊕Key)→ℚ
  | .inl i,.inl j | .inr i,.inr j => if jnt then lift false i j else 0
  | .inl i,.inr j | .inr j,.inl i => lift true i j

private def idx : Key→ℕ
  | .inl i=>i.val
  | .inr s=>match ∑ i∈s.val,2^i.val with
    | 3=>3 | 5=>4 | 6=>5 | _=>6
private def weight (joint : Bool) (x : Key⊕Key) : ℚ :=
  let k := x.elim idx (fun i=>7+idx i)
  if joint then ([15999,8412,9306,6840,2674,208,208,9306,8412,15999,208,2674,6840,208] : List ℚ)[k]?.getD 1
  else ([3133,1847,851,1711,851,236,236,851,1847,3133,236,851,1711,236] : List ℚ)[k]?.getD 1

def schurPrice (jnt : Bool) : ℚ := if jnt then 24/5 else 4

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem certificates : ∀ s : Bool, (∀ i j,0≤both s i j) ∧
    (∀ i j,both s i j=both s j i) ∧ (∀ i,0<weight s i) ∧ 0 ≤ schurPrice s ∧
    (∀ i, ∑ j,both s i j*weight s j ≤ schurPrice s*weight s i) := by decide +kernel

noncomputable def scalar (s : Bool) (x y : Key→ℝ) : ℝ := ∑ i,x i*∑ j,(lift s i j:ℝ)*y j

private theorem certified (s : Bool) (x y : Key⊕Key→ℝ) :
    |∑ i,y i*∑ j,(both s i j:ℝ)*x j| ≤
      (schurPrice s:ℝ)*√(∑ i,x i^2)*√(∑ i,y i^2) := by
  obtain ⟨hn,hs,hw,hp,hr⟩ := certificates s
  apply MiddleRecords.schur_weighted_form _ (fun i=>(weight s i:ℝ))
  · intro i j; exact_mod_cast hn i j
  · intro i j; exact_mod_cast hs i j
  · intro i; exact_mod_cast hw i
  · exact_mod_cast hp
  · intro i; exact_mod_cast hr i

private theorem split_form {I : Type} [Fintype I] (C : I⊕I→I⊕I→ℝ) (x y z w : I→ℝ) :
    (∑ i,Sum.elim x y i*∑ j,C i j*Sum.elim z w j)=
    (∑ i,x i*∑ j,C (.inl i) (.inl j)*z j)+(∑ i,x i*∑ j,C (.inl i) (.inr j)*w j)+
    (∑ i,y i*∑ j,C (.inr i) (.inl j)*z j)+(∑ i,y i*∑ j,C (.inr i) (.inr j)*w j) := by
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_add,sum_add_distrib]; ring

private theorem split_sq {I : Type} [Fintype I] (x y : I→ℝ) :
    (∑ i,Sum.elim x y i^2)=(∑ i,x i^2)+∑ i,y i^2 := by simp [Fintype.sum_sum_type]

theorem scalar_fold (x y : Key→ℝ) :
    scalar true x y≤4*√(∑ i,x i^2)*√(∑ i,y i^2) := by
  have h := certified false (Sum.elim (fun _=>0) y) (Sum.elim x (fun _=>0))
  rw [split_form,split_sq,split_sq] at h
  simp only [both,Bool.false_eq_true,ite_false,
    Rat.cast_zero,zero_mul,mul_zero,zero_pow (by decide : 2≠0),sum_const_zero,zero_add,add_zero,schurPrice,Rat.cast_ofNat] at h
  exact (le_abs_self _).trans (h.trans_eq (by ring))

theorem scalar_matching (x y : Key→ℝ) :
    scalar false x y≤(24/5:ℝ)*√(∑ i,x i^2)*√(∑ i,y i^2) := by
  have h := certified true (Sum.elim y (fun _=>0)) (Sum.elim x (fun _=>0))
  rw [split_form,split_sq,split_sq] at h
  simp only [both,ite_true,mul_zero,zero_mul,zero_pow (by decide : 2≠0),sum_const_zero,
    add_zero,schurPrice,Rat.cast_div,Rat.cast_ofNat] at h
  exact (le_abs_self _).trans (h.trans_eq (by ring))

theorem scalar_joint (x y : Key→ℝ) :
    scalar false x x+scalar false y y+2*scalar true x y ≤
      (24/5:ℝ)*((∑ i,x i^2)+∑ i,y i^2) := by
  have h := certified true (Sum.elim x y) (Sum.elim x y)
  simp only [split_form,split_sq,both,ite_true,schurPrice,Rat.cast_div,Rat.cast_ofNat] at h
  have tr : (∑ i,y i*∑ j,(lift true j i:ℝ)*x j) = scalar true x y := by
    simp only [scalar,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _; ring
  rw [tr] at h
  have hn : 0≤(∑ i,x i^2)+∑ i,y i^2 := by positivity
  rw [mul_assoc,Real.mul_self_sqrt hn] at h
  apply le_trans _ h
  apply le_trans _ (le_abs_self _)
  dsimp only [scalar]
  linarith

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
