module

public import Sarkozy.Cuts.Projection
public import Sarkozy.Spectral.GlueMatching

/-! A counting-norm estimate on a rectangular kernel transfers to two
finite laws whose single-point weights have a common upper bound. -/
@[expose] public section
namespace Sarkozy.Cuts

open Finset Sarkozy.Recentering
open Sarkozy.Influence (OpBound)

theorem kernelForm_of_counting_norm {X Y : Type} [Fintype X] [Fintype Y] (μ : FiniteLaw X) (ν : FiniteLaw Y)
    (K : X→Y→ℝ) {A C : ℝ} (ha : 0≤A) (hc : 0≤C) (hm : ∀ x,μ.weight x≤A) (hn : ∀ y,ν.weight y≤A)
    (hop : OpBound univ univ K C) (f : X→ℝ) (g : Y→ℝ) :
    |kernelForm μ ν K f g|≤C*A*nrm μ f*nrm ν g := by
  have mass {V : Type} [Fintype V] (ρ : FiniteLaw V) (hρ : ∀ z,ρ.weight z≤A) (v : V→ℝ) :
      Real.sqrt (∑ z,(ρ.weight z*v z)^2) ≤ Real.sqrt A*nrm ρ v := by
    unfold nrm ip FiniteLaw.expect
    rw [←Real.sqrt_mul ha,mul_sum]
    apply Real.sqrt_le_sqrt; apply sum_le_sum; intro z _
    have H := mul_le_mul_of_nonneg_right (hρ z) (mul_nonneg (ρ.nonneg z) (sq_nonneg (v z)))
    nlinarith only [H]
  have h := Spectral.bilinear_of_opBound K hc hop (fun x => μ.weight x*f x) (fun y => ν.weight y*g y)
  have e : kernelForm μ ν K f g=∑ x,∑ y, μ.weight x*f x*K x y*(ν.weight y*g y) := by
    simp only [kernelForm,LinearMap.mk₂_apply]
    apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; ring
  rw [e]; refine h.trans ?_
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (mass μ hm f) hc) (mass ν hn g) (Real.sqrt_nonneg _)
    (mul_nonneg hc (mul_nonneg (Real.sqrt_nonneg _) (nrm_nonneg _ _)))).trans_eq
  calc _ = C*(Real.sqrt A)^2*nrm μ f*nrm ν g := by ring
       _ = _ := by rw [Real.sq_sqrt ha]

end Sarkozy.Cuts
