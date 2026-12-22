module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval

/-! # A six-query closing criterion for the square-difference exponent

The two moment estimates and the comparison inequalities at a possible first
failure imply a cardinality bound for all square-difference-free subsets of
the integers. The signed index energy, envelopes and first-stage energy in
the statement are arbitrary functions satisfying the displayed hypotheses.
The application to the paper's concrete choices requires proving these
hypotheses for those choices. -/

@[expose] public section

namespace Sarkozy.ClosingCriterion

open Filter
open scoped Topology

/-- An energy assigns a real value to each integer scale and finite set of integers. -/
abbrev Energy := ℕ → Finset ℤ → ℝ

/-- A subset of the integer interval `[1,N]` having no positive square difference. -/
def admissible (N : ℕ) (A : Finset ℤ) : Prop :=
  A ⊆ Finset.Icc 1 (N : ℤ) ∧
    ∀ x ∈ A, ∀ y ∈ A, ∀ m : ℕ, 1 ≤ m → x - y ≠ (m : ℤ)^2

/-- Density at scale `L`, relative to the ambient interval of length `863660 * L`. -/
noncomputable def densityAt (L : ℕ) (A : Finset ℤ) : ℝ :=
  (A.card : ℝ) / ((863660 * L : ℕ) : ℝ)

/-- The induction threshold, with scale decay `1814179/2000000000` and density exponent
`1014587/1000000`, multiplied by the induction constant `C`. -/
noncomputable def targetEnergy (C : ℝ) (L : ℕ) (A : Finset ℤ) : ℝ :=
  C * (L : ℝ)^(-(1814179/2000000000 : ℝ)) * densityAt L A ^ (1014587/1000000 : ℝ)

/-- Test an inequality at a possible first scale where the target energy estimate fails. -/
def atFirstFailure (Y : Energy) (Q : ℕ → Finset ℤ → Prop) : Prop :=
  ∀ᶠ L : ℕ in atTop, ∀ C : ℝ, 1 ≤ C →
    (∀ k : ℕ, 1 ≤ k → k < L → ∀ B, admissible (863660*k) B → Y k B ≤ targetEnergy C k B) →
    ∀ A, admissible (863660*L) A → targetEnergy C L A < Y L A → Q L A

set_option warn.sorry false in
/-- Six-query conditional closing criterion for the published saving. The input
energies are the reference, first-stage, comparison, signed index, mean and
single-half envelope energies. The two envelope inequalities are stated together.
Verifying these estimates for the physical laws is a separate mathematical step. -/
theorem cardinality_of_six_query_estimates (Y Yfs Yν Jν eL eR VL VR : Energy)
    (L₀ J W H M c : ℝ) (ε : ℕ → ℝ)
    (hθ : 63/64 * L₀ + J + W + H < 1) (hM : 0 < M) (hc : 0 ≤ c)
    (hε : Tendsto ε atTop (𝓝 0))
    (hmoment : ∀ L : ℕ, 1 ≤ L → ∀ A, admissible (863660*L) A →
      densityAt L A ^ (72 : ℕ) ≤ Y L A ∧
      Y L A ≤ M * (L : ℝ) ^ (1/10000 : ℝ) * densityAt L A ^ (2 : ℕ))
    (hclose : atFirstFailure Y fun L A =>
      let r := c * (L : ℝ) ^ (-(1/825 : ℝ)) * densityAt L A
      let y := Y L A
      64 * Yν L A ≤ Jν L A + (64 * W + ε L) * y + r ∧
      Jν L A ≤ Yν L A + ((VL L A - eL L A) + (VR L A - eR L A)) / 2 ∧
      VL L A ≤ (64 * J + ε L) * y + r ∧ VR L A ≤ (64 * J + ε L) * y + r ∧
      (1 - L₀ - ε L) * y - r ≤ Yfs L A ∧
      63 * (Yfs L A - Yν L A) - (eL L A + eR L A)/2 ≤ (64 * H - 1 + ε L) * y + r) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 1 ≤ N → ∀ A, admissible N A →
      (A.card : ℝ) ≤ D * (N : ℝ)^(1-1814179/141970826000 : ℝ) := by
  sorry

end Sarkozy.ClosingCriterion
