module

public import Sarkozy.Param.Criterion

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
  let P : Param.Params := { Param.Params.paper with densityExponent := 1014587 / 1000000 }
  have hvalid : P.Valid := by
    apply Param.Params.InPaperRange.valid
    · constructor <;> norm_num [P, Param.Params.paper, Param.Params.ofDecay, decay,
        cancellationDecay, momentSlack]
    · norm_num [P, Param.Params.paper, Param.Params.ofDecay, blockScale]
  have hsaving : P.saving = (1814179/141970826000 : ℝ) := by
    norm_num [Param.Params.saving, P, Param.Params.paper, Param.Params.ofDecay, slots, decay]
  have hclosed : Param.ClosingEstimates P Y 6 L₀ J W H := by
    refine { Yfs := Yfs, Yν := Yν, Jν := Jν, eL := eL, eR := eR, VL := VL, VR := VR,
             εwrap := ε, εenv := ε, εfirst := ε, εjoint := ε,
             cwrap := c, cenv := c, cfirst := c, cjoint := c,
             εwrap_tendsto := hε, εenv_tendsto := hε, εfirst_tendsto := hε,
             εjoint_tendsto := hε, cwrap_nonneg := hc, cenv_nonneg := hc,
             cfirst_nonneg := hc, cjoint_nonneg := hc,
             wrap := ?_, frame := ?_, envelopeL := ?_, envelopeR := ?_, firstStage := ?_, joint := ?_ }
    all_goals
      filter_upwards [hclose] with L h
      intro C hC hind A hA hbad
      obtain ⟨hw, hf, hL, hR, hs, hj⟩ := h C hC hind A hA hbad
      norm_num only [show (2 : ℝ)^6 = 64 by norm_num, show (64 : ℝ)-1 = 63 by norm_num]
      first | exact hw | exact hf | exact hL | exact hR | exact hs | exact hj
  have hnum : Comparison.jointTheta 6 L₀ J W H < 1 := by
    norm_num [Comparison.jointTheta] at hθ ⊢
    exact hθ
  have out := Param.powerSavingBound_of_closingEstimates hvalid hnum hM
    (fun L hL A hA => (hmoment L hL A hA).1) (fun L hL A hA => (hmoment L hL A hA).2) hclosed
  rw [Param.PowerSavingBound, hsaving] at out
  exact out

end Sarkozy.ClosingCriterion
