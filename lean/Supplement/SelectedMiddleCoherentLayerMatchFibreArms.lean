module

public import Supplement.SelectedMiddleCoherentLayerMatchCube
public import Supplement.SelectedMiddleCoherentOneArm

/-! Two independent free Paley coordinates can use the same auxiliary label.
Their signed transforms are squared and averaged over that label before the
two test functions are compared by Cauchy--Schwarz. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.L20Cap
open Sarkozy.SpectralC.TwoLabel
open Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion (fibre_bound)

variable {A B X Z : Type*} [Fintype A] [Fintype B] [Fintype X] [Fintype Z]

private theorem modulated_eq (α : FiniteLaw A) (β : FiniteLaw B) (π : FiniteLaw Z) (K : A→B→ℝ)
    (u : A→Z→ℝ) (v : B→Z→ℝ) (f g) :
    kernelForm α β (fun x y=>K x y*ip π (u x) (v y)) f g =
    π.expect (fun t=>kernelForm α β K (fun x=>u x t*f x) (fun y=>v y t*g y)) := by
  simp only [kernelForm_apply,ip]
  rw [expect_comm π α]
  apply α.expect_congr;intro x
  simp_rw [←β.expect_const_mul];rw [expect_comm π β]
  apply β.expect_congr;intro y
  rw [←FiniteLaw.expect_const_mul,←FiniteLaw.expect_mul_const,←FiniteLaw.expect_const_mul]
  exact π.expect_congr (fun t=>by ring)

private theorem core_eq (α : FiniteLaw A) (β : FiniteLaw B) (μ : FiniteLaw X)
    (K : A→B→ℝ) (f g) :
    kernelForm (α.product μ) (β.product μ) (fun x y=>K x.1 y.1) f g =
    kernelForm α β K (fun x=>μ.expect (fun i=>f (x,i))) (fun y=>μ.expect (fun j=>g (y,j))) := by
  simp only [kernelForm_apply,FiniteLaw.expect_product,FiniteLaw.expect_const_mul,FiniteLaw.expect_mul_const]

theorem diagonal_fibres (α : FiniteLaw A) (β : FiniteLaw B) (μ : FiniteLaw X) (π : FiniteLaw Z)
    (K : A→B→ℝ) (L : A→Z→ℝ) (R : B→Z→ℝ) (P : X→Z→ℝ)
    {a c : ℝ} (ha : 0≤a) (hc : 0≤c) (hK : Bound α β K a)
    (hL : ∀ x t,|L x t|≤1) (hR : ∀ y t,|R y t|≤1)
    (hP : ∀ h,nrm μ (recOp π P h)≤c*nrm π h) :
    Bound (α.product μ) (β.product μ) (fun x y=>K x.1 y.1*
      ip π (fun t=>L x.1 t*P x.2 t) (fun t=>R y.1 t*P y.2 t)) (a*c*c) := by
  intro f g
  let F := fun t x=>L x t*recAdj μ P (fun i=>f (x,i)) t
  let G := fun t y=>R y t*recAdj μ P (fun j=>g (y,j)) t
  have hF := fibre_bound α μ π L P hL hc hP f
  have hG := fibre_bound β μ π R P hR hc hP g
  have eq : kernelForm (α.product μ) (β.product μ) (fun x y=>K x.1 y.1*
      ip π (fun t=>L x.1 t*P x.2 t) (fun t=>R y.1 t*P y.2 t)) f g =
      π.expect (fun t=>kernelForm α β K (F t) (G t)) := by
    rw [modulated_eq]
    apply π.expect_congr;intro t
    rw [core_eq]
    simp only [F,G,recAdj,mul_assoc,FiniteLaw.expect_const_mul]
  rw [eq]
  apply (π.abs_expect_le _).trans
  apply (π.expect_mono (fun t=>hK (F t) (G t))).trans
  simp_rw [mul_assoc a]
  rw [FiniteLaw.expect_const_mul]
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_ip_le π (fun t=>nrm α (F t)) (fun t=>nrm β (G t)))) ha).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hF hG (nrm_nonneg _ _) (mul_nonneg hc (nrm_nonneg _ _))) ha).trans_eq
  ring

def onlyValue (Y : Type*) : (Fin 1→Y) ≃ Y where
  toFun x := x 0
  invFun t := fun _=>t
  left_inv x := by funext i;fin_cases i;rfl
  right_inv _ := rfl

variable {p : ℕ} [Fact p.Prime]

theorem single_character_bound (hp : p≠2) (h : ZMod p→ℝ) :
    nrm (cube p (Fin 1)) (recOp (fieldLaw p) (fun x t=>chi (t-x 0)) h) ≤ (Real.sqrt p)⁻¹*nrm (fieldLaw p) h := by
  apply nrm_le_of_sq_le _ _ (by positivity)
  rw [nrm_sq_expect,nrm_sq_expect]
  have e : (cube p (Fin 1)).expect (fun x=>recOp (fieldLaw p) (fun y t=>chi (t-y 0)) h x ^ 2) =
      (fieldLaw p).expect (fun x=>characterMap h x^2) := uniform_reindex (onlyValue (ZMod p)) (fun x=>characterMap h x^2)
  rw [e,inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  exact characterMap_sq hp h

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Matching
