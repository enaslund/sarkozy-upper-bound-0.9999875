module

public import Supplement.SelectedMiddleRootTiltTriangleLeading
public import Supplement.SelectedMiddleRootTiltComponentEstimates

/-! Inserting a Gram score in a kernel that acts on just one component
of a product law. The passive coordinate supplies the gain in (L2). -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Passive
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Labellings Sarkozy.PositiveRoots

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]

/-- Project the passive component onto a score feature, keeping its auxiliary
label and the entire active triangle. -/
noncomputable def proj (ν : FiniteLaw Y) (A : X → I → ℝ) (B : Y → I → ℝ)
    (f : X × Y → ℝ) (s : I) (x : X) := A x s * ν.expect (fun y => B y s*f (x,y))

private theorem energy (μ : FiniteLaw X) (ν : FiniteLaw Y) (ρ : FiniteLaw I)
    (A : X → I → ℝ) (B : Y → I → ℝ) {a : ℝ} (ha : 0≤a)
    (hA : ∀ x s, |A x s|≤1) (hB : ∀ v, nrm ρ (recAdj ν B v)≤a*nrm ν v)
    (f : X × Y → ℝ) : nrm ρ (fun s => nrm μ (proj ν A B f s)) ≤ a*nrm (μ.product ν) f := by
  apply nrm_le_of_sq_le _ _ ha
  simp only [nrm_sq_expect,FiniteLaw.expect_product]
  rw [Cuts.expect_comm]
  calc
    _ ≤ μ.expect (fun x => ρ.expect (fun s => (recAdj ν B (fun y => f (x,y)) s)^2)) := by
      apply μ.expect_mono; intro x; apply ρ.expect_mono; intro s
      unfold proj recAdj; rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 (hA x s))
    _ ≤ μ.expect (fun x => a^2*ν.expect (fun y => (f (x,y))^2)) := by
      apply μ.expect_mono; intro x
      have h := pow_le_pow_left₀ (nrm_nonneg _ _) (hB (fun y => f (x,y))) 2
      simpa only [nrm_sq_expect,mul_pow] using h
    _ = _ := μ.expect_const_mul _ _

/-- The Gram multiplier `E_s (A_x B_y)(A_x' B_y')` in the full product
space, with the kernel acting on the first component. -/
noncomputable def inserted (ρ : FiniteLaw I) (A : X → I → ℝ) (B : Y → I → ℝ)
    (K : X → X → ℝ) (u v : X × Y) := K u.1 v.1 * ρ.expect
      (fun s => (A u.1 s*B u.2 s)*(A v.1 s*B v.2 s))

private theorem factor (μ : FiniteLaw X) (ν : FiniteLaw Y) (ρ : FiniteLaw I)
    (A : X → I → ℝ) (B : Y → I → ℝ) (K : X → X → ℝ) (f g : X × Y → ℝ) :
    kernelForm (μ.product ν) (μ.product ν) (inserted ρ A B K) f g =
      ρ.expect (fun s => kernelForm μ μ K (proj ν A B f s) (proj ν A B g s)) := by
  let law := μ.product ν
  let T (s : I) (u v : X × Y) := f u*K u.1 v.1*((A u.1 s*B u.2 s)*(A v.1 s*B v.2 s))*g v
  have bulk : kernelForm law law (inserted ρ A B K) f g =
      law.expect (fun u => law.expect (fun v => ρ.expect (fun s => T s u v))) := by
    rw [kernelForm_apply]
    refine law.expect_congr fun u => ?_
    rw [←FiniteLaw.expect_const_mul]
    refine law.expect_congr fun v => ?_
    simp only [T,inserted,←FiniteLaw.expect_mul_const,←FiniteLaw.expect_const_mul]
    exact ρ.expect_congr fun s => by ring
  have slice (s : I) : law.expect (fun u => law.expect (T s u)) =
      kernelForm μ μ K (proj ν A B f s) (proj ν A B g s) := by
    rw [kernelForm_apply,FiniteLaw.expect_product]
    refine μ.expect_congr fun x => ?_
    simp only [law,FiniteLaw.expect_product]
    rw [Cuts.expect_comm]
    unfold proj
    rw [←FiniteLaw.expect_const_mul]
    refine μ.expect_congr fun x' => ?_
    rw [show (A x s*ν.expect (fun y => B y s*f (x,y))) *
        (K x x'*(A x' s*ν.expect (fun y => B y s*g (x',y)))) =
        ν.expect (fun y => B y s*f (x,y)) *
        ((A x s*K x x'*A x' s)*ν.expect (fun y => B y s*g (x',y))) by ring,
      ←FiniteLaw.expect_mul_const]
    refine ν.expect_congr fun y => ?_
    simp only [T,←FiniteLaw.expect_const_mul]
    exact ν.expect_congr fun y' => by ring
  rw [bulk]
  simp_rw [Cuts.expect_comm law ρ]
  exact ρ.expect_congr slice

/-- Inserting one Gram multiplier costs the square of the passive transform
norm. This holds uniformly for every signed active kernel and all joint tests. -/
theorem form (μ : FiniteLaw X) (ν : FiniteLaw Y) (ρ : FiniteLaw I)
    (A : X → I → ℝ) (B : Y → I → ℝ) (K : X → X → ℝ) {a C : ℝ} (ha : 0≤a) (hC : 0≤C)
    (hA : ∀ x s, |A x s|≤1) (hB : ∀ v, nrm ρ (recAdj ν B v)≤a*nrm ν v)
    (hK : ∀ f g, |kernelForm μ μ K f g|≤C*nrm μ f*nrm μ g) (f g : X × Y → ℝ) :
    |kernelForm (μ.product ν) (μ.product ν) (inserted ρ A B K) f g| ≤
      C*a^2*nrm (μ.product ν) f*nrm (μ.product ν) g := by
  rw [factor]
  apply (ρ.abs_expect_le _).trans
  apply (ρ.expect_mono (fun s => hK (proj ν A B f s) (proj ν A B g s))).trans
  simp_rw [mul_assoc,FiniteLaw.expect_const_mul]
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (abs_ip_le ρ (fun s => nrm μ (proj ν A B f s)) (fun s => nrm μ (proj ν A B g s)))) hC).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (energy μ ν ρ A B ha hA hB f)
    (energy μ ν ρ A B ha hA hB g) (nrm_nonneg _ _) (mul_nonneg ha (nrm_nonneg _ _))) hC).trans_eq
  ring

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Passive
