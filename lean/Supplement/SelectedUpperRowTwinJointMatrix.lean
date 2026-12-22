module

public import Supplement.SelectedUpperRowTwinFoldPrices
public import Sarkozy.MiddleRecords.CollisionMatrix

/-! An integer weighted Schur bound for the full coupled, two-layer
ordinary F star matrix. Its rows include all singleton and higher-support features. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Joint
open Finset Sarkozy.JointRows Sarkozy.JointRows.StarOps
abbrev Arm := ↥(sets2 (Fin 6))
abbrev Key := Fin 6 ⊕ Arm
def scale : Key→ℤ := Sum.elim Fold.weight (fun t=>Fold.arm t.val)
def coeff (s : Bool) : Key→Key→ℤ
  | .inl i,.inl j => matrix s i j
  | .inl i,.inr T => ∏j∈T.val,matrix s i j
  | .inr T,.inl j => ∏i∈T.val,matrix s i j
  | .inr _,.inr _ => 0
def lift (s : Bool) (i j : Key) := scale i*scale j*|coeff s i j|
def both : (Key⊕Key)→(Key⊕Key)→ℤ
  | .inl i,.inl j | .inr i,.inr j => lift false i j
  | .inl i,.inr j | .inr j,.inl i => lift true i j

private def pointWeight (left : Bool) (i : Fin 6) : ℤ :=
  if group i=1 then 440 else if (group i=0) = (left=true) then 1000 else 574
/-- Each array is indexed by the binary mask of the support.  Starting with
the six point weights on each side, each used arm entry is the greater of one
and the ceiling of its weighted point-row sum divided by 45/2.  The finite
inequality below checks every entry of the resulting witness. -/
private def armWeight (left : Bool) (T : Finset (Fin 6)) : ℤ :=
  let vals : Array ℤ := if left then
    #[1,1,1,638,1,178,178,178,1,178,178,178,280,178,178,178,
      1,79,79,79,1,1,1,1,1,1,1,1,1,1,1,1,
      1,79,79,79,1,1,1,1,1,1,1,1,1,1,1,1,
      434,79,79,79,1,1,1,1,1,1,1,1,1,1,1,1]
    else
    #[1,1,1,434,1,1,1,1,1,1,1,1,280,1,1,1,
      1,79,79,79,178,1,1,1,178,1,1,1,178,1,1,1,
      1,79,79,79,178,1,1,1,178,1,1,1,178,1,1,1,
      638,79,79,79,178,1,1,1,178,1,1,1,178,1,1,1]
  vals[∑i∈T,2^i.val]?.getD 1

private def weight : (Key⊕Key)→ℤ
  | .inl (.inl i)=>pointWeight true i
  | .inr (.inl i)=>pointWeight false i
  | .inl (.inr T)=>armWeight true T.val
  | .inr (.inr T)=>armWeight false T.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem finite_budget : (∀i j,0≤both i j) ∧ (∀i j,both i j=both j i) ∧
    (∀i,0<weight i) ∧ (∀i,2*∑j,both i j*weight j≤45*weight i) := by decide +kernel

noncomputable def scalar (s : Bool) (x y : Key→ℝ) := ∑ i,x i*∑ j,(lift s i j:ℝ)*y j
private theorem certified (x y : Key⊕Key→ℝ) :
    |∑ i,y i*∑ j,(both i j:ℝ)*x j| ≤ (45/2)*√(∑ i,x i^2)*√(∑ i,y i^2) := by
  obtain ⟨hn,hs,hw,hr⟩ := finite_budget
  apply MiddleRecords.schur_weighted_form _ (fun i=>(weight i:ℝ))
  · intro i j; exact_mod_cast hn i j
  · intro i j; exact_mod_cast hs i j
  · intro i; exact_mod_cast hw i
  · norm_num
  · intro i
    have h : (2:ℝ)*∑j,(both i j:ℝ)*weight j≤45*weight i := by exact_mod_cast hr i
    linarith only [h]

private theorem split_form {I : Type} [Fintype I] (C : I⊕I→I⊕I→ℝ) (x y z w : I→ℝ) :
    (∑ i,Sum.elim x y i*∑ j,C i j*Sum.elim z w j)=
    (∑ i,x i*∑ j,C (.inl i) (.inl j)*z j)+(∑ i,x i*∑ j,C (.inl i) (.inr j)*w j)+
    (∑ i,y i*∑ j,C (.inr i) (.inl j)*z j)+(∑ i,y i*∑ j,C (.inr i) (.inr j)*w j) := by
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_add,sum_add_distrib]; ring

private theorem split_sq {I : Type} [Fintype I] (x y : I→ℝ) :
    (∑ i,Sum.elim x y i^2)=(∑ i,x i^2)+∑ i,y i^2 := by simp [Fintype.sum_sum_type]

theorem scalar_matching (x y : Key→ℝ) :
    scalar false x y ≤ (45/2:ℝ)*√(∑ i,x i^2)*√(∑ i,y i^2) := by
  let z : Key→ℝ := fun _=>0
  have h := certified (Sum.elim y z) (Sum.elim x z)
  simp only [split_form,split_sq,both,z,mul_zero,sum_const_zero,zero_mul,add_zero,show (0:ℝ)^2=0 by norm_num] at h
  exact ((le_abs_self _).trans h).trans_eq (by ring)

theorem scalar_joint (x y : Key→ℝ) :
    scalar false x x+scalar false y y+2*scalar true x y ≤
      (45/2:ℝ)*((∑ i,x i^2)+∑ i,y i^2) := by
  have h := certified (Sum.elim x y) (Sum.elim x y)
  simp only [split_form,split_sq,both] at h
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

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Joint
