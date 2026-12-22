module

public import Supplement.SelectedMiddleL20TiltSquare

/-! Conditioning a one-sided row test. The only additional row error uses
the norm of the deleted indicator, whose square is exactly its probability. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Conditioning
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots
variable {X : Type*} [Fintype X] (μ : FiniteLaw X) (A : X→Prop) [DecidablePred A]

noncomputable def lift (f : X→ℝ) (x : X) := (if A x then 1 else 0)*f x

theorem form (hP : 0<prob μ A) (K : X→X→ℝ) (f g : X→ℝ) :
    kernelForm (condLaw μ A hP) (condLaw μ A hP) K f g=
      kernelForm μ μ K (lift A f) (lift A g)/(prob μ A)^2 := by
  unfold lift
  simp only [kernelForm,LinearMap.mk₂_apply,condLaw]
  rw [sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> simp
  field_simp

theorem probability : prob μ A ≤ 1 := by
  apply μ.expect_le_const; intro x; split <;> norm_num

theorem lift_norm (hP : 0<prob μ A) (f : X→ℝ) : nrm μ (lift A f) ≤ nrm (condLaw μ A hP) f := by
  apply (abs_le_of_sq_le_sq' _ (nrm_nonneg _ _)).2
  change nrm μ (fun x => (if A x then (1:ℝ) else 0)*f x)^2 ≤ _
  rw [nrm_condLaw μ A hP]
  exact mul_le_of_le_one_left (sq_nonneg _) (probability μ A)

theorem bad_norm : nrm μ (fun x => if A x then 0 else 1)^2=1-prob μ A := by
  rw [nrm_sq_expect,prob,←FiniteLaw.expect_const μ 1,←FiniteLaw.expect_sub]
  apply μ.expect_congr; intro x; split <;> norm_num

theorem row (hP : 0<prob μ A) (K : X→X→ℝ) {c e t : ℝ} (hc : 0≤c) (he : 0≤e) (ht : 0≤t)
    (bad : 1-prob μ A ≤ t^2)
    (full : ∀ f g,|kernelForm μ μ K f g| ≤ c*nrm μ f*nrm μ g)
    (one : ∀ f,|kernelForm μ μ K f (fun _ => 1)| ≤ e*nrm μ f) (f : X→ℝ) :
    |kernelForm (condLaw μ A hP) (condLaw μ A hP) K f (fun _ => 1)| ≤
      (e+c*t)/(prob μ A)^2*nrm (condLaw μ A hP) f := by
  let F := lift A f
  let B (x : X) : ℝ := if A x then 0 else 1
  have b : nrm μ B ≤ t := (abs_le_of_sq_le_sq' ((bad_norm μ A).trans_le bad) ht).2
  have split : lift A (fun _ => 1)=(fun _ => 1)-B := by funext x; dsimp [lift,B]; split <;> norm_num
  rw [form,split,map_sub,abs_div,abs_of_nonneg (sq_nonneg (prob μ A))]
  apply (div_le_div_of_nonneg_right (abs_sub _ _) (sq_nonneg _)).trans
  have h := (full F B).trans (mul_le_mul_of_nonneg_left b (mul_nonneg hc (nrm_nonneg _ _)))
  have H := add_le_add (one F) h
  apply (div_le_div_of_nonneg_right H (sq_nonneg _)).trans
  have e0 := add_nonneg he (mul_nonneg hc ht)
  calc (e*nrm μ F+c*nrm μ F*t)/(prob μ A)^2 = (e+c*t)/(prob μ A)^2*nrm μ F := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (lift_norm μ A hP f) (div_nonneg e0 (sq_nonneg _))

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Conditioning
