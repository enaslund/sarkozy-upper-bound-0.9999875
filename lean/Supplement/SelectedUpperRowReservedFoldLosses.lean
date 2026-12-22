module

public import Supplement.SelectedUpperRowReservedFoldConditional

/-! Marginal and deleted-edge estimates for the uniform admissible law.
All row estimates persist at pins outside the base support, which have
zero weight. Column estimates follow by exchanging the outer triples. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.FoldProduct
open Finset Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

theorem row_losses (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b x : Y p) :
    let μ := physicalBase hp h3 W b
    (∑ y,μ.weight (x,y)*mark (crossBad x y))≤((1901/100)/(p:ℝ))*(Thin.left μ).weight x ∧
    (∑ y,μ.weight (x,y)*mark (insideBad y))≤((1201/100)/(p:ℝ))*(Thin.left μ).weight x := by
  intro μ
  classical
  by_cases hx : rowOK b x
  · have E (F : Y p→ℝ) : (∑ y,μ.weight (x,y)*F y)=(Thin.left μ).weight x*(pinnedBox hp h3 W b x hx).expect F := by
      simp only [μ,pinned_factor hp h3 W b x hx,mul_assoc,←mul_sum,FiniteLaw.expect]
    rw [E,E]
    obtain ⟨A,B⟩ := pinned_losses hp h3 W b x hx
    exact ⟨(mul_le_mul_of_nonneg_left A ((Thin.left μ).nonneg x)).trans_eq (mul_comm ..),
      (mul_le_mul_of_nonneg_left B ((Thin.left μ).nonneg x)).trans_eq (mul_comm ..)⟩
  · have z (y : Y p) : μ.weight (x,y)=0 := by rw [support_weight,ite_eq_right (fun h=>hx h.1)]
    simp only [Thin.left_weight,z,zero_mul,mul_zero,sum_const_zero,le_refl,and_self]

open Classical in
theorem proportional (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) (hb : Function.Injective b)
    (ν : FiniteLaw (Y p×Y p)) (k : ℝ) (hν : ∀ z,ν.weight z=if Admissible b z.1 z.2 then k else 0) :
    ∃ Z : ℝ, 0<Z ∧ ∀ x y,Z*ν.weight (x,y)=(physicalBase hp h3 W b).weight (x,y)*mark (Admissible b x y) := by
  obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero (ν.total.trans_ne one_ne_zero)
  have hA : Admissible b z.1 z.2 := by by_contra h; exact hz ((hν z).trans (ite_eq_right h))
  have zk : ν.weight z=k := (hν z).trans (ite_eq_left hA)
  have hk : 0<k := (lt_of_le_of_ne (ν.nonneg z) hz.symm).trans_eq zk
  refine ⟨atom b/k,div_pos (atom_pos hp h3 W b) hk,?_⟩
  intro x y; rw [hν]; change _*(if Admissible b x y then k else 0)=_
  by_cases e : Admissible b x y
  · rw [ite_eq_left e,support_weight,ite_eq_left ((admissible_iff b x y hb).mp e).1]; simp [mark,e,hk.ne']
  · simp [e,mark]

open Classical in
theorem marginal_and_deleted (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) (hb : Function.Injective b)
    (ν : FiniteLaw (Y p×Y p)) (Z : ℝ) (hZ : ∀ x y,Z*ν.weight (x,y)=(physicalBase hp h3 W b).weight (x,y)*mark (Admissible b x y)) (x : Y p) :
    let μ := physicalBase hp h3 W b
    (Function.Injective x → (1-40/(p:ℝ))*(Thin.left μ).weight x ≤ Z*(Thin.left ν).weight x ∧
      Z*(Thin.left ν).weight x≤(Thin.left μ).weight x) ∧
    (∑ y,Thin.removed μ ν Z Function.Injective Function.Injective x y)≤((191/10)/(p:ℝ))*(Thin.left μ).weight x := by
  intro μ
  change ∀ x y,Z*ν.weight (x,y)=μ.weight (x,y)*mark (Admissible b x y) at hZ
  have losses := row_losses hp h3 W b x
  have q := (show 0≤(p:ℝ)⁻¹ by positivity)
  have qL := mul_nonneg q ((Thin.left μ).nonneg x)
  have L (y : Y p) := μ.nonneg (x,y)
  have hsub (y : Y p) : Z*ν.weight (x,y)≤μ.weight (x,y) := by
    rw [hZ]; by_cases h : Admissible b x y <;> simp [mark,h,L]
  have Upper : Z*(Thin.left ν).weight x≤(Thin.left μ).weight x := by rw [Thin.left_weight,Thin.left_weight,mul_sum]; exact sum_le_sum (fun y _=>hsub y)
  constructor
  · intro hi
    refine ⟨?_,Upper⟩
    have pt (y : Y p) : μ.weight (x,y)-Z*ν.weight (x,y) ≤ μ.weight (x,y)*mark (crossBad x y)+μ.weight (x,y)*mark (insideBad y) := by
      rw [hZ]
      by_cases ok : baseOK b x y
      · by_cases cross : crossBad x y <;> by_cases inside : insideBad y <;>
          simp [admissible_iff b x y hb,ok,hi,cross,inside,mark,L]
      · have z : μ.weight (x,y)=0 := by rw [support_weight,ite_eq_right ok]
        simp [z]
    have S := sum_le_sum (fun y (_ : y∈univ)=>pt y)
    simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,←Thin.left_weight] at S
    have C := S.trans (add_le_add losses.1 losses.2)
    change (Thin.left μ).weight x - Z*(Thin.left ν).weight x ≤ _ at C
    simp only [div_eq_mul_inv] at C ⊢; linarith only [C,qL]
  · have pt (y : Y p) : Thin.removed μ ν Z Function.Injective Function.Injective x y ≤ μ.weight (x,y)*mark (crossBad x y) := by
      unfold Thin.removed
      split
      next h =>
        rw [hZ]
        by_cases ok : baseOK b x y
        · have Iy : ¬insideBad y := fun i=>(inside_iff y).mp i h.2
          by_cases c : crossBad x y <;> simp [admissible_iff b x y hb,ok,h.1,Iy,c,mark]
        · have z : μ.weight (x,y)=0 := by rw [support_weight,ite_eq_right ok]
          simp [z]
      next _ => exact mul_nonneg (L y) (mark_nonneg _)
    apply ((sum_le_sum (fun y _=>pt y)).trans losses.1).trans
    apply mul_le_mul_of_nonneg_right _ ((Thin.left μ).nonneg x)
    exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg p)

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.FoldProduct
