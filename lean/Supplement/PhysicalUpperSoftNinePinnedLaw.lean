module

public import Supplement.PhysicalUpperSoftNineJointDensity
public import Sarkozy.Misc.Operators

/-! Fix a complete half by point masses and integrate the other nine labels
uniformly. The resulting law reads the original half coordinates exactly. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Sarkozy.Labellings Sarkozy.FiveType.Blocks Sarkozy.Misc
variable {p : ℕ} [Fact p.Prime]

noncomputable def fixedLaws (x : I → ZMod p) (v : Whole) : FiniteLaw (ZMod p) :=
  Sum.elim (fun i : I => pointMass (x i)) (fun _ : I => FiniteLaw.uniform (ZMod p))
    ((finSumFinEquiv (m:=9) (n:=9)).symm v)

theorem fixed_left (x : I → ZMod p) (i : I) : fixedLaws x (left i)=pointMass (x i) :=
  congrArg (Sum.elim (fun j : I => pointMass (x j)) (fun _ : I => FiniteLaw.uniform (ZMod p)))
    ((finSumFinEquiv (m:=9) (n:=9)).symm_apply_apply (Sum.inl i))

theorem fixed_right (x : I → ZMod p) (i : I) : fixedLaws x (right i)=FiniteLaw.uniform (ZMod p) :=
  congrArg (Sum.elim (fun j : I => pointMass (x j)) (fun _ : I => FiniteLaw.uniform (ZMod p)))
    ((finSumFinEquiv (m:=9) (n:=9)).symm_apply_apply (Sum.inr i))

theorem fixed_uniform (x : I → ZMod p) (v : Whole) (hv : v∉pinned) : fixedLaws x v=FiniteLaw.uniform (ZMod p) := by
  obtain ⟨s,rfl⟩ := (finSumFinEquiv (m:=9) (n:=9)).surjective v
  cases s with
  | inl i =>
    exfalso
    exact hv (mem_filter.mpr ⟨mem_univ _,i.isLt⟩)
  | inr i => exact fixed_right x i

def packedPair : (I → ZMod p) × (I → ZMod p) ≃ (Whole → ZMod p) where
  toFun z := pack z.1 z.2
  invFun f := (fun i => f (left i),fun i => f (right i))
  left_inv := by rintro ⟨x,y⟩; exact Prod.ext (funext (pack_left x y)) (funext (pack_right x y))
  right_inv f := by
    funext v
    obtain ⟨s,rfl⟩ := (finSumFinEquiv (m:=9) (n:=9)).surjective v
    cases s with
    | inl i => exact pack_left _ _ i
    | inr i => exact pack_right _ _ i

private theorem fixed_weight (x a y : I → ZMod p) :
    (blockLaw (fixedLaws x)).weight (pack a y)=(if a=x then 1 else 0)*(flat p).weight y := by
  change (∏ v,(fixedLaws x v).weight (pack a y v))=_
  rw [Fin.prod_univ_add (a:=9) (b:=9)]
  have L : (∏ i : I,(fixedLaws x (left i)).weight (pack a y (left i)))=if a=x then 1 else 0 := by
    simp only [fixed_left,pack_left,pointMass]
    by_cases h : a=x
    · simp [h]
    · rw [ite_eq_right h]
      obtain ⟨i,hi⟩ : ∃ i,a i≠x i := not_forall.mp (fun e => h (funext e))
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have R : (∏ i : I,(fixedLaws x (right i)).weight (pack a y (right i)))=(flat p).weight y := by
    simp only [fixed_right,pack_right,flat,FiniteLaw.uniform,prod_const,card_univ,Fintype.card_fun,
      Fintype.card_fin,ZMod.card,Nat.cast_pow,inv_pow]
  rw [L,R]

theorem fixed_expect (x : I → ZMod p) (f : (Whole → ZMod p) → ℝ) :
    (blockLaw (fixedLaws x)).expect f=(flat p).expect (fun y => f (pack x y)) := by
  unfold FiniteLaw.expect
  rw [←(packedPair (p:=p)).sum_comp (fun t => (blockLaw (fixedLaws x)).weight t*f t),Fintype.sum_prod_type]
  change (∑ a,∑ y,(blockLaw (fixedLaws x)).weight (pack a y)*f (pack a y))=_
  rw [sum_eq_single x]
  · simp only [fixed_weight,ite_true,one_mul]
  · intro a _ ha
    simp only [fixed_weight,ite_eq_right ha,zero_mul,sum_const_zero]
  · simp

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
