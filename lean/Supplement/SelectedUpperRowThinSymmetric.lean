module

public import Supplement.SelectedUpperRowThinPair

/-! Symmetric restrictions of a reversible pair law. The fraction lost
from each charged row controls both the Schur and the marginal costs. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Thin
open Finset Sarkozy.Peyre
variable {X : Type} [Fintype X] [DecidableEq X]

theorem corr_of_retained (μ ν : FiniteLaw (X×X)) (P : X→Prop) {c Z d : ℝ}
    (hc : 0≤c) (hZ : 0<Z) (hd : 0≤d) (d1 : d<1)
    (h : CorrLe μ Prod.fst Prod.snd c)
    (rev : ∀ x y,μ.weight (x,y)=μ.weight (y,x)) (rev' : ∀ x y,ν.weight (x,y)=ν.weight (y,x))
    (scaled : ∀ x y,Z*ν.weight (x,y)≤μ.weight (x,y))
    (off : ∀ x y,¬(P x ∧ P y) → ν.weight (x,y)=0)
    (keep : ∀ x,P x → (1-d)*(left μ).weight x≤Z*(left ν).weight x) :
    CorrLe ν Prod.fst Prod.snd ((c+(d/(1-d))^2+d)/(1-d)) := by
  classical
  have sym (π : FiniteLaw (X×X)) (H : ∀ x y,π.weight (x,y)=π.weight (y,x)) (x : X) :
      (right π).weight x=(left π).weight x := by rw [right_weight,left_weight];exact sum_congr rfl (fun y _=>H y x)
  have row (x : X) (hx : P x) : (1-d)*(left μ).weight x≤Z*(left ν).weight x ∧
      Z*(left ν).weight x≤(1-d+d)*(left μ).weight x := by
    refine ⟨keep x hx,?_⟩
    rw [sub_add_cancel,one_mul,left_weight,left_weight,mul_sum]
    exact sum_le_sum fun y _=>scaled x y
  have lost (x : X) : ∑y,removed μ ν Z P P x y ≤ d*(left μ).weight x := by
    by_cases hx : P x
    · have small (y : X) : removed μ ν Z P P x y≤μ.weight (x,y)-Z*ν.weight (x,y) := by
        unfold removed;split <;> first | exact le_rfl | exact sub_nonneg.mpr (scaled x y)
      apply (sum_le_sum (fun y _=>small y)).trans
      rw [sum_sub_distrib,←mul_sum,←left_weight,←left_weight]
      linarith only [keep x hx]
    · have zero (y : X) : removed μ ν Z P P x y=0 := by simp [removed,hx]
      rw [sum_eq_zero (fun y _=>zero y)]
      exact mul_nonneg hd ((left μ).nonneg _)
  apply corr μ ν P P hc hd hZ (sub_pos.mpr d1) hd h scaled off row
  · intro y hy;rw [sym _ rev y,sym _ rev' y];exact row y hy
  · exact lost
  · intro y;rw [sym _ rev y];apply le_trans (le_of_eq ?_) (lost y)
    apply sum_congr rfl;intro x _;unfold removed;rw [rev x y,rev' x y];by_cases h : P x <;> by_cases k : P y <;> simp [h,k]

end Sarkozy.RecordInduction.UpperPrime.JointRows.Thin
