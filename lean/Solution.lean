module

public import Sarkozy.Kernel.IndicatorCorollary

@[expose] public section

namespace Sarkozy.Kernel
open Finset

/-- The Fourier transform of the indicator of `S`, divided by the ambient length `N`. -/
noncomputable def indicatorTransform (N : ℕ) (S : Finset ℤ) (ξ : ℝ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ S, expPhase (-(n : ℝ) * ξ)

/-- The ordered-interval square-difference kernel bound, uniform in the set, modulus,
residue classes, cutoff, and intervals once the fixed constants are chosen. -/
theorem squareDifferenceFreeKernel (CD CH : ℝ) (hCD : 1 ≤ CD) (hCH : 1 ≤ CH) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ H : ℝ, CH⁻¹ * (N : ℝ) ^ (1/40 : ℝ) ≤ H → H ≤ CH * (N : ℝ) ^ (1/40 : ℝ) →
      ∀ D : ℕ, (D : ℝ) ≤ CD * (N : ℝ) ^ (1/20 : ℝ) →
      ∀ a b : ℤ, IsNonvanishingSquareClass D (b-a) →
      ∀ A : Finset ℤ, A ⊆ Icc 1 (N : ℤ) →
        (∀ x ∈ A, ∀ y ∈ A, ∀ m : ℕ, 1 ≤ m → x-y ≠ (m : ℤ)^2) →
      ∀ u₁ v₁ u₂ v₂ : ℤ, v₁ < u₂ →
        let S := classPart A u₁ v₁ a D
        let T := classPart A u₂ v₂ b D
        ‖(D : ℂ) * ∑ ξ ∈ frequencySet H D, unitQuadraticAverage ξ *
          indicatorTransform N S (-(ξ : ℝ)) * indicatorTransform N T (ξ : ℝ)‖ ≤
          C * (N : ℝ) ^ (-(1/120 : ℝ)) * Real.sqrt ((S.card : ℝ) * T.card) / N := by
  obtain ⟨C, hC, N₀, h⟩ := prop_kernel20_squareDifferenceFree _ _ _ cor_kernel20_admissible CD CH hCD hCH
  refine ⟨C, hC, N₀, ?_⟩
  intro N hN H hH₁ hH₂ D hD a b hab A hA hf u₁ v₁ u₂ v₂ huv
  have hrate : (1/20 : ℝ)/2 = 1/40 := by norm_num
  have hgain : (1/20 : ℝ)/6 = 1/120 := by norm_num
  rw [hrate] at h
  have bound := h N hN H hH₁ hH₂ D hD a b hab A ⟨hA, hf⟩ u₁ v₁ u₂ v₂ huv
  have hF (S : Finset ℤ) (t : ℝ) : kernelTransform N (setIndicator S) t = indicatorTransform N S t := by
    simp only [kernelTransform, indicatorTransform, setIndicator_support]
    congr 1
    apply sum_congr rfl
    intro n hn
    simp [setIndicator_apply, hn]
  simpa only [hgain, hF] using bound

end Sarkozy.Kernel
