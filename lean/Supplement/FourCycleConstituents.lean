module

public import Supplement.FourCycleNonsplitTrace

/-! The four-cycle inequality from the representation-theoretic identification
of the spectrum with the six constituent values at the end of §15. The three
character values are expressed as traces of the actual projective permutations. -/

@[expose] public section

namespace Sarkozy.DLK

open Finset Sarkozy.Characters
open scoped Classical
attribute [local instance] torusFintype

variable (p : ℕ) [Fact p.Prime]
local notation "K" => GaloisField p 2
noncomputable local instance : Fintype K := Fintype.ofFinite _
local notation "U" => NormOneTorus (ZMod p) K
theorem quadratic_rank : Module.finrank (ZMod p) K = 2 :=
  GaloisField.finrank p (by decide : 2 ≠ 0)

/-- The constant and the two standard-coordinate eigenvalues, and the three
character-table cases with their relevant class parameters. -/
inductive Constituent where
  | constant
  | standardSym
  | zeroMode
  | principal (μ : (ZMod p)ˣ →* ℂˣ) (hμ : μ^2 ≠ 1)
  | cuspidal (α : K) (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α)
      (ν : U →* ℂˣ) (hν : ν^2 ≠ 1)
  | twistedSteinberg (α : K) (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α)

noncomputable def Constituent.value (hp2 : p ≠ 2) : Constituent p → ℂ
  | .constant => -((p : ℂ) - 1)
  | .standardSym => 2
  | .zeroMode => 0
  | .principal μ _ =>
    fourCycleTwistedTrace (projectiveTranslation (p := p)) / p +
      (1/2 : ℂ) * ∑ a ∈ (univ : Finset (ZMod p)ˣ).erase 1,
        ((μ a : ℂ) + (μ⁻¹ a : ℂ)) * (fourCycleTwistedTrace (projectiveDilation a) / ((p : ℂ)-1))
  | .cuspidal α ha ν _ =>
    -fourCycleTwistedTrace (projectiveTranslation (p := p)) / p -
      (1/2 : ℂ) * ∑ s ∈ (univ : Finset U).erase 1,
        ((ν s : ℂ) + (ν⁻¹ s : ℂ)) *
          (fourCycleTwistedTrace (normOneProjectivePerm (quadratic_rank p) α ha s) / (p+1))
  | .twistedSteinberg α ha =>
    (1/2 : ℂ) * ((∑ a ∈ (univ : Finset (ZMod p)ˣ).erase 1,
      chiC p (a : ZMod p) * (fourCycleTwistedTrace (projectiveDilation a) / ((p : ℂ)-1))) -
      ∑ s ∈ (univ : Finset U).erase 1, (normOneParity hp2 s : ℂ) *
        (fourCycleTwistedTrace (normOneProjectivePerm (quadratic_rank p) α ha s) / (p+1)))

theorem Constituent.norm_value_le (hp2 : p ≠ 2) (c : Constituent p) :
    ‖c.value p hp2‖ ≤ 2 * (p : ℝ) := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
  cases c with
  | constant =>
    change ‖-((p : ℂ) - 1)‖ ≤ _
    rw [norm_neg]
    have he : (p : ℂ) - 1 = ((p : ℝ) - 1 : ℝ) := by push_cast; rfl
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp)]
    linarith
  | standardSym => change ‖(2 : ℂ)‖ ≤ _; norm_num; exact (Fact.out (p := p.Prime)).one_lt.le
  | zeroMode => change ‖(0 : ℂ)‖ ≤ _; rw [norm_zero]; positivity
  | principal μ hμ =>
    simp only [value]
    have hμ₀ : μ ≠ 1 := fun e => hμ (by rw [e]; ext x; simp only [MonoidHom.pow_apply, MonoidHom.one_apply, one_pow])
    rw [fourCycle_principal_trace hp2 hμ₀]
    exact norm_splitTorusSum_le hp2 μ
  | cuspidal α ha ν hν =>
    simp only [value]
    have hν₀ : ν ≠ 1 := fun e => hν (by rw [e]; ext x; simp only [MonoidHom.pow_apply, MonoidHom.one_apply, one_pow])
    rw [fourCycle_cuspidal_trace hp2 (quadratic_rank p) α ha hν₀]
    exact nonsplitTorusSum_norm_le hp2 _
  | twistedSteinberg α ha =>
    simp only [value]
    rw [fourCycle_twisted_steinberg_trace hp2 (quadratic_rank p) α ha]
    exact norm_twisted_steinberg_scalar_le hp2 (quadratic_rank p)

/-- The representation-theoretic input is spectral membership. It contains
no bound on eigenvalues, operator norms, or character sums. -/
def ConstituentClassification : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2), ∀ μ ∈ spectrum ℝ (fourCycleMat p),
    ∃ c : Constituent p, (μ : ℂ) = c.value p hp2

theorem fourCycle_of_constituents (h : ConstituentClassification) : Target.FourCycle := by
  apply fourCycle_iff_spectral.mpr
  intro p _ hp2 μ hμ
  obtain ⟨c, hc⟩ := h p hp2 μ hμ
  have hn := c.norm_value_le p hp2
  rwa [← hc, Complex.norm_real, Real.norm_eq_abs] at hn

end Sarkozy.DLK
