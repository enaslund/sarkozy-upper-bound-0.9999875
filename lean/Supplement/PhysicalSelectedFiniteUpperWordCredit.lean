module

public import Supplement.PhysicalSelectedFiniteUpperClosing

/-! On every nonempty finite-upper comparison word, its two actual mean
words pay the absolute signed form. Summing before cancellation recovers
twice the positive comparison mass from the earlier signed residual. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Filter Finset Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordInduction.Production
  Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper
open scoped Topology

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail

/-- Signed diagonal integral on a single upper word in the chosen channel. -/
noncomputable abbrev wordEnergy (c : Channel) (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) : ℝ :=
  term (base H c L) (letter H c L) (Fₗ L B) ω

/-- Both signs of the same word are paid by the arithmetic mean of its
left and right CP6 diagonal energies. -/
theorem abs_word_le_means (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) :
    |wordEnergy H .comparison L B ω| ≤ (wordEnergy H .left L B ω+wordEnergy H .right L B ω)/2 := by
  let Z := barHalf (Fₗ L B)
  have bracket := word_bracket H L ω
  have pos := bracket.nonneg Z Z
  have neg := bracket.nonneg ((-1:ℝ) • Z) Z
  simp only [reservedCut.form_smul_left,reservedCut.form_smul_right,Z,form_barHalf_eq_diagonal] at pos neg
  unfold wordEnergy term
  exact abs_le.mpr ⟨by linarith only [pos],by linarith only [neg]⟩

/-- Sum of the positive parts, over all nonempty upper words, of the
actual comparison energy in its physical orientation. -/
noncomputable def positiveComparisonMass (L : ℕ) (B : Finset ℤ) : ℝ :=
  ∑ ω ∈ words H L, max (wordEnergy H .comparison L B ω) 0

theorem positiveComparisonMass_nonneg (L : ℕ) (B : Finset ℤ) : 0 ≤ positiveComparisonMass H L B :=
  sum_nonneg fun _ _ => le_max_right ..

/-- The upper means pay one signed subtraction and twice the mass of
all positive comparison words, even when their total signed sum is negative. -/
theorem positive_words_paid (L : ℕ) (B : Finset ℤ) :
    2*positiveComparisonMass H L B-changedEnergy H .comparison L B ≤
      (changedEnergy H .left L B + changedEnergy H .right L B)/2 := by
  have pay (ω : Choice ((productionData H).CL.T L)) :
      4*max (wordEnergy H .comparison L B ω) 0 ≤
        2*wordEnergy H .comparison L B ω+wordEnergy H .left L B ω+wordEnergy H .right L B ω := by
    have h := abs_le.mp (abs_word_le_means H L B ω)
    by_cases hp : 0 ≤ wordEnergy H .comparison L B ω
    · rw [max_eq_left hp]
      linarith only [h.2]
    · rw [max_eq_right (le_of_not_ge hp)]
      linarith only [h.1]
  have total := sum_le_sum (s:=words H L) (fun ω _ => pay ω)
  simp only [sum_add_distrib,←mul_sum] at total
  simp only [positiveComparisonMass,changedEnergy_words,wordEnergy] at total ⊢
  linarith only [total]

/-- The direct four-energy residual after spending both signs of the CP6
bracket independently on every upper word. -/
noncomputable def wordResidual (L : ℕ) (B : Finset ℤ) := residual H L B-2*positiveComparisonMass H L B

theorem wordResidual_le (L : ℕ) (B : Finset ℤ) : wordResidual H L B ≤ residual H L B := by
  unfold wordResidual
  linarith only [positiveComparisonMass_nonneg H L B]

theorem four_energies_le_wordResidual (L : ℕ) (B : Finset ℤ) :
    63 * (energyFirst (productionData H).FS.lam Fₗ L B - energyComparison (productionData H).CL.ν Fₗ L B) -
      (energyMean Fₗ (productionData H).ME.ML L B + energyMean Fₗ (productionData H).ME.MR L B)/2 ≤ wordResidual H L B := by
  have pay := positive_words_paid H L B
  unfold energyComparison energyMean
  rw [form_barHalf_eq_diagonal,form_barHalf_eq_diagonal,form_barHalf_eq_diagonal]
  change 63*(_ - diagonalIntegral (tensorLaw (full H .comparison L)) _) -
    (diagonalIntegral (tensorLaw (full H .left L)) _ + diagonalIntegral (tensorLaw (full H .right L)) _)/2 ≤ _
  unfold wordResidual residual baseEnergy changedEnergy at *
  simp only [diagonalIntegral_sub] at pay ⊢
  linarith only [pay]

/-- A bound on the discounted residual implies the physical joint price. -/
theorem jointBound_of_wordResidual (price : ℝ)
    (h : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ c : ℝ, 0 ≤ c ∧
      Param.AtCounterexamples params (productionData H).Y fun L B =>
        wordResidual H L B ≤ (64*price-1+ε L)*(productionData H).Y L B + remainder c L B) :
    JointBound (productionData H) price := by
  obtain ⟨ε,hε,c,hc,h⟩ := h
  refine ⟨ε,hε,c,hc,?_⟩
  filter_upwards [h] with L he
  intro C hC hprev B hB hY
  have hcard : Fintype.card Chamber = 6 := by decide
  rw [hcard]
  norm_num only [Nat.reducePow,Nat.cast_ofNat,Nat.reduceSub]
  exact (four_energies_le_wordResidual H L B).trans (he C hC hprev B hB hY)

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
