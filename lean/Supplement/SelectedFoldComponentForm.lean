module

public import Supplement.SelectedFoldComponentKernels

/-! Recover the individual component from its two star arms, accounting for
the constant correction in the doubly projected character feature. -/
@[expose] public section
namespace Sarkozy.RecordInduction.VerifiedFold.Component
open Finset Matrix Sarkozy.PrimeGram Sarkozy.SignedComponents Sarkozy.SignedEstimates
  Sarkozy.SignedDecomp Sarkozy.SignedDecompCrude Sarkozy.Labellings
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)

noncomputable def leftArm (t : ℝ) : Fin 3 → ℝ := ![-(1-t),1,1-t]
noncomputable def rightArm (u v : ℝ) : Fin 3 → ℝ := ![v,u,u*v]
noncomputable def star (t u v : ℝ) (x y : Fin 3 → F) := left t x y+right u v x y-((1-t)-u*v)*pF⁻¹

theorem component_star_eq (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    {m : (Fin 3 → F) → ℝ} (h12 : ∀ x : Fin 3 → F, x 1 = x 2 → m x = 0)
    (t u v : ℝ) (f g : (Fin 3 → F) → ℝ) :
    starForm m (leftArm t) (rightArm u v) f g =
      ∑ x, ∑ y, m x*m y*f x*g y*star t u v x y := by
  unfold starForm
  simp only [Fin.sum_univ_three,leftArm,rightArm,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  rw [uip_B0_W hR,uip_B1_W hR,uip_B2_W hR h12,uip_W_B0 hR,uip_W_B1 hR,uip_W_B2 hR h12]
  simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold star left right chC chD PrimeGram.chB PrimeGram.chA
  rw [chiR_swap h3 (y 0) (x 2),chiR_swap h3 (x 0) (y 2),chiR_swap h3 (x 0) (y 1)]
  ring

theorem individual_form (hF : (injLabellings F (foldGraph (Fin 2))).Nonempty)
    (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) (h19 : 19 ≤ Fintype.card F)
    (t u v : ℝ) (f g : (Fin 3 → F) → ℝ) :
    E2 (Vk t u v) f g = (1+((1-t)-u*v)*pF⁻¹)*(Enu f*Enu g) +
      starForm (m0 hF).weight (leftArm t) (rightArm u v) (divG hF f) (divG hF g) +
      E2 (fun x y => left t x y*right u v x y) f g - E2 (removed t u v) f g := by
  have hc : E2 (fun _ _ => (1:ℝ)) f g = Enu f*Enu g := by
    unfold E2 Enu
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [←hc,component_star_eq hR h3 (m0_off12 hF),← E2_eq_m hF hR h3 h19]
  unfold E2
  simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [kernel_split]
  unfold star
  ring

end Sarkozy.RecordInduction.VerifiedFold.Component
