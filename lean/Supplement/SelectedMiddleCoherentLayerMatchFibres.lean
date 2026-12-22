module

public import Supplement.SelectedMiddleCoherentLayerMatchLaw

/-! A uniform operator bound on every slice with the unused coordinates fixed
gives the same bound on the full independent cubes. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
open Finset Sarkozy.Cuts Sarkozy.Recentering

variable {A B X Y : Type*} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

theorem mean_slice_norm (α : FiniteLaw A) (μ : FiniteLaw X) (f : A×X→ℝ) :
    α.expect (fun a=>nrm μ (fun x=>f (a,x)))≤nrm (α.product μ) f := by
  apply (le_abs_self _).trans
  apply (abs_expect_le_nrm α _).trans_eq
  apply (sq_eq_sq₀ (nrm_nonneg _ _) (nrm_nonneg _ _)).mp
  simp only [nrm_sq_expect,FiniteLaw.expect_product]

theorem bound_fibres (α : FiniteLaw A) (μ : FiniteLaw X) (β : FiniteLaw B) (ν : FiniteLaw Y)
    (K : A×X→B×Y→ℝ) {c : ℝ} (hc : 0≤c) (h : ∀ a b, Bound μ ν (fun x y=>K (a,x) (b,y)) c) :
    Bound (α.product μ) (β.product ν) K c := by
  intro f g
  have split : kernelForm (α.product μ) (β.product ν) K f g =
      α.expect (fun a=>β.expect (fun b=>kernelForm μ ν (fun x y=>K (a,x) (b,y))
        (fun x=>f (a,x)) (fun y=>g (b,y)))) := by
    simp only [kernelForm_apply,FiniteLaw.expect_product]
    apply α.expect_congr;intro a
    rw [expect_comm β μ]
    apply μ.expect_congr;intro x
    rw [FiniteLaw.expect_const_mul]
  rw [split]
  apply (α.abs_expect_le _).trans
  calc _ ≤ α.expect (fun a=>β.expect (fun b=>c*nrm μ (fun x=>f (a,x))*nrm ν (fun y=>g (b,y)))) := by
            apply α.expect_mono;intro a
            exact (β.abs_expect_le _).trans (β.expect_mono fun b=>h a b _ _)
       _ = c*α.expect (fun a=>nrm μ (fun x=>f (a,x)))*β.expect (fun b=>nrm ν (fun y=>g (b,y))) := by
            simp only [FiniteLaw.expect_const_mul,FiniteLaw.expect_mul_const]
       _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (mean_slice_norm α μ f) hc) (mean_slice_norm β ν g)
         (β.expect_nonneg (fun _=>nrm_nonneg _ _)) (mul_nonneg hc (nrm_nonneg _ _))

theorem bound_arms (μ : FiniteLaw X) (ν : FiniteLaw Y) (K : X→Y→ℝ) {c : ℝ} (hc : 0≤c) (h : Bound μ ν K c)
    (L : X→ℝ) (R : Y→ℝ) (hL : ∀ x,|L x|≤1) (hR : ∀ y,|R y|≤1) :
    Bound μ ν (fun x y=>L x*R y*K x y) c := by
  intro f g
  have e : kernelForm μ ν (fun x y=>L x*R y*K x y) f g=kernelForm μ ν K (fun x=>L x*f x) (fun y=>R y*g y) := by
    simp only [kernelForm,LinearMap.mk₂_apply]
    apply sum_congr rfl;intro x _
    exact sum_congr rfl (fun y _=>by ring)
  rw [e]
  have nl : nrm μ (fun x=>L x*f x)≤nrm μ f := by simpa only [one_mul] using nrm_mul_le μ L f zero_le_one hL
  have nr : nrm ν (fun y=>R y*g y)≤nrm ν g := by simpa only [one_mul] using nrm_mul_le ν R g zero_le_one hR
  exact (h _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left nl hc) nr (nrm_nonneg _ _) (mul_nonneg hc (nrm_nonneg _ _)))

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
