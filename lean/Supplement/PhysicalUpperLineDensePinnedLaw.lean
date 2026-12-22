module

public import Supplement.PhysicalUpperLineDensePinnedKernel
public import Supplement.PhysicalUpperLineDenseChartDensity
public import Sarkozy.Misc.Operators

/-! Point masses on the fixed sites and independent uniform values on the free
eighteen sites realize conditioning on an arbitrary number of labels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Insertion.External
open Finset Sarkozy.Labellings Sarkozy.FiveType.Blocks Sarkozy.Misc
variable {m p : ℕ} [Fact p.Prime]

noncomputable def fixedLaws (x : Fin m → ZMod p) (v : Sites m) : FiniteLaw (ZMod p) :=
  Sum.elim (fun i : Fin m => pointMass (x i)) (fun _ : I => FiniteLaw.uniform (ZMod p))
    ((finSumFinEquiv (m:=m) (n:=18)).symm v)

theorem fixed_left (x : Fin m → ZMod p) (i : Fin m) : fixedLaws x (left i)=pointMass (x i) :=
  congrArg (Sum.elim (fun j : Fin m => pointMass (x j)) (fun _ : I => FiniteLaw.uniform (ZMod p)))
    ((finSumFinEquiv (m:=m) (n:=18)).symm_apply_apply (Sum.inl i))

theorem fixed_right (x : Fin m → ZMod p) (i : I) : fixedLaws x (right m i)=FiniteLaw.uniform (ZMod p) :=
  congrArg (Sum.elim (fun j : Fin m => pointMass (x j)) (fun _ : I => FiniteLaw.uniform (ZMod p)))
    ((finSumFinEquiv (m:=m) (n:=18)).symm_apply_apply (Sum.inr i))

theorem fixed_uniform (x : Fin m → ZMod p) (v : Sites m) (hv : v∉pinned m) : fixedLaws x v=FiniteLaw.uniform (ZMod p) := by
  obtain ⟨s,rfl⟩ := (finSumFinEquiv (m:=m) (n:=18)).surjective v
  cases s with
  | inl i =>
    exfalso
    exact hv (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  | inr i => exact fixed_right x i

def packedPair : (Fin m → ZMod p) × (I → ZMod p) ≃ (Sites m → ZMod p) where
  toFun z := pack z.1 z.2
  invFun f := (fun i => f (left i),fun i => f (right m i))
  left_inv := by rintro ⟨x,y⟩; exact Prod.ext (funext (pack_left x y)) (funext (pack_right x y))
  right_inv f := by
    funext v
    obtain ⟨s,rfl⟩ := (finSumFinEquiv (m:=m) (n:=18)).surjective v
    cases s with
    | inl i => exact pack_left _ _ i
    | inr i => exact pack_right _ _ i

private theorem fixed_weight (x a : Fin m → ZMod p) (y : I → ZMod p) :
    (blockLaw (fixedLaws x)).weight (pack a y)=(if a=x then 1 else 0)*(flat p).weight y := by
  change (∏ v,(fixedLaws x v).weight (pack a y v))=_
  rw [Fin.prod_univ_add (a:=m) (b:=18)]
  have L : (∏ i : Fin m,(fixedLaws x (left i)).weight (pack a y (left i)))=if a=x then 1 else 0 := by
    simp only [fixed_left,pack_left,pointMass]
    by_cases h : a=x
    · simp [h]
    · rw [ite_eq_right h]
      obtain ⟨i,hi⟩ : ∃ i,a i≠x i := not_forall.mp (fun e => h (funext e))
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have R : (∏ i : I,(fixedLaws x (right m i)).weight (pack a y (right m i)))=(flat p).weight y := by
    simp only [fixed_right,pack_right,flat,FiniteLaw.uniform,prod_const,card_univ,Fintype.card_fun,
      Fintype.card_fin,ZMod.card,Nat.cast_pow,inv_pow]
  rw [L,R]

theorem fixed_expect (x : Fin m → ZMod p) (f : (Sites m → ZMod p) → ℝ) :
    (blockLaw (fixedLaws x)).expect f=(flat p).expect (fun y => f (pack x y)) := by
  unfold FiniteLaw.expect
  rw [←(packedPair (m:=m) (p:=p)).sum_comp (fun t => (blockLaw (fixedLaws x)).weight t*f t),Fintype.sum_prod_type]
  change (∑ a,∑ y,(blockLaw (fixedLaws x)).weight (pack a y)*f (pack a y))=_
  rw [sum_eq_single x]
  · simp only [fixed_weight,ite_true,one_mul]
  · intro a _ ha
    simp only [fixed_weight,ite_eq_right ha,zero_mul,sum_const_zero]
  · simp

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Insertion.External
