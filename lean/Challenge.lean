module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic

/-! # Cancellation for square-difference-free sets on two ordered residue classes

For sets in `[1,N]` with no positive square difference, restrict to two ordered
intervals and to two residue classes of a modulus `D`. If their difference is a
nonvanishing square class, the pairing of their normalized Fourier transforms
against the unit quadratic average gains a factor of `N^(-1/120)` relative to
the geometric mean of their sizes divided by `N`. The cutoff is of order
`N^(1/40)` and the modulus can be as large as a fixed multiple of `N^(1/20)`.

This is the indicator case of the actual-square kernel estimate in §7 and
Appendix C of *An Upper Bound Exponent of 0.9999873 for Square-Difference-Free
Sets*, at the parameters used in the paper. -/

@[expose] public section

namespace Sarkozy.Kernel
open Finset

/-- The additive phase `exp(2πit)`. -/
noncomputable def expPhase (t : ℝ) : ℂ := Real.fourierChar t

/-- Representatives in `[0,1)` of rationals of reduced denominator at most `L`. -/
noncomputable def boundedRationals (L : ℕ) : Finset ℚ :=
  ((univ : Finset (Fin L × Fin L)).image
    (fun v => (v.1.val : ℚ) / (v.2.val + 1))).filter (fun b => 0 ≤ b ∧ b < 1 ∧ b.den ≤ L)

/-- Those frequencies whose denominator is squarefree and coprime to `D`. -/
noncomputable def frequencySet (H : ℝ) (D : ℕ) : Finset ℚ :=
  (boundedRationals ⌊H⌋₊).filter (fun ξ => Squarefree ξ.den ∧ Nat.Coprime ξ.den D)

/-- The mean of `exp(2πi ξ m²)` over reduced residue classes modulo the denominator of `ξ`. -/
noncomputable def unitQuadraticAverage (ξ : ℚ) : ℂ :=
  ((Nat.totient ξ.den : ℕ) : ℂ)⁻¹ *
    ∑ m ∈ (range ξ.den).filter (fun m => Nat.Coprime m ξ.den), expPhase ((ξ : ℝ) * (m : ℝ)^2)

/-- At each prime power dividing `D`, the class has even valuation and square
unit part. At 2 at least three digits of the unit part remain, and it is 1 modulo 8. -/
def IsNonvanishingSquareClass (D : ℕ) (r : ℤ) : Prop :=
  3 ≤ D.factorization 2 ∧
  ∀ p : ℕ, p.Prime → p ∣ D →
    ∃ j : ℕ, ∃ u : ℤ, ¬ (p : ℤ) ∣ u ∧
      r ≡ (p : ℤ) ^ (2 * j) * u [ZMOD (p : ℤ) ^ (D.factorization p)] ∧
      (if p = 2 then 2 * j + 3 ≤ D.factorization 2 ∧ u ≡ 1 [ZMOD 8]
        else 2 * j < D.factorization p ∧ IsSquare (u : ZMod p))

/-- The part of `A` in the interval `[u,v]` and the residue class `c` modulo `D`. -/
noncomputable def classPart (A : Finset ℤ) (u v c : ℤ) (D : ℕ) : Finset ℤ :=
  A.filter (fun x => u ≤ x ∧ x ≤ v ∧ x ≡ c [ZMOD (D : ℤ)])

/-- The Fourier transform of the indicator of `S`, divided by the ambient length `N`. -/
noncomputable def indicatorTransform (N : ℕ) (S : Finset ℤ) (ξ : ℝ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ S, expPhase (-(n : ℝ) * ξ)

set_option warn.sorry false in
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
  sorry

end Sarkozy.Kernel
