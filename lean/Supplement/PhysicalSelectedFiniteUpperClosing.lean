module

public import Supplement.PhysicalSelectedFiniteUpperPairing

/-! Remove the two nonempty finite-upper mean contributions from the four-energy
inequality. They pay one entire copy of the signed comparison loss on those
same upper words. All quantities below use the original signed Gram background. -/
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

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail

/-- Energy of the empty upper word. The full comparison or matching law is
still present at every exterior coordinate. -/
noncomputable def baseEnergy (c : Channel) (L : ℕ) (B : Finset ℤ) : ℝ :=
  diagonalIntegral (tensorLaw (base H c L)) (Fₗ L B)

/-- Energy of all nonempty upper words on this channel, with its physical sign. -/
noncomputable def changedEnergy (c : Channel) (L : ℕ) (B : Finset ℤ) : ℝ :=
  diagonalIntegral (tensorLaw (full H c L) - tensorLaw (base H c L)) (Fₗ L B)

theorem changedEnergy_words (c : Channel) (L : ℕ) (B : Finset ℤ) :
    changedEnergy H c L B =
      ∑ ω ∈ words H L, term (base H c L) (letter H c L) (Fₗ L B) ω := by
  rw [changedEnergy,expand,diagonalIntegral_sum]
  rfl

/-- The two increments of the actual CP6 means jointly pay the comparison
loss on every nonempty upper support, even when the signed loss is negative. -/
theorem upper_loss_le_mean (L : ℕ) (B : Finset ℤ) :
    -changedEnergy H .comparison L B ≤ (changedEnergy H .left L B + changedEnergy H .right L B)/2 := by
  let Z := barHalf (Fₗ L B)
  have q := (difference_bracket H L).nonneg Z Z
  simp only [Z,form_barHalf_eq_diagonal] at q
  unfold changedEnergy
  linarith only [q]

/-- Exact residual available after the common upper transfer. This expression
has no nonempty upper mean energies and preserves the comparison sign. -/
noncomputable def residual (L : ℕ) (B : Finset ℤ) : ℝ :=
  63 * (energyFirst (productionData H).FS.lam Fₗ L B - baseEnergy H .comparison L B) -
    (baseEnergy H .left L B + baseEnergy H .right L B)/2 - 62 * changedEnergy H .comparison L B

private theorem full_eq (c : Channel) (L : ℕ) (B : Finset ℤ) :
    diagonalIntegral (tensorLaw (full H c L)) (Fₗ L B) = baseEnergy H c L B + changedEnergy H c L B := by
  rw [baseEnergy,changedEnergy,diagonalIntegral_sub]
  ring

/-- Pointwise estimate on the actual four physical energies, valid for all
stages and all test sets, including the zero test. -/
theorem four_energies_le (L : ℕ) (B : Finset ℤ) :
    63 * (energyFirst (productionData H).FS.lam Fₗ L B - energyComparison (productionData H).CL.ν Fₗ L B) -
      (energyMean Fₗ (productionData H).ME.ML L B + energyMean Fₗ (productionData H).ME.MR L B)/2 ≤
    residual H L B := by
  unfold energyComparison energyMean
  rw [form_barHalf_eq_diagonal,form_barHalf_eq_diagonal,form_barHalf_eq_diagonal]
  change 63*(_ - diagonalIntegral (tensorLaw (full H .comparison L)) _) -
    (diagonalIntegral (tensorLaw (full H .left L)) _ + diagonalIntegral (tensorLaw (full H .right L)) _)/2 ≤ _
  rw [full_eq,full_eq,full_eq]
  unfold residual
  linarith only [upper_loss_le_mean H L B]

/-- A bound on the empty-upper comparison and mean energies and the actual
signed nonempty upper comparison at coefficient 62 implies the published
joint comparison at the requested price. -/
theorem jointBound_of_residual (price : ℝ)
    (h : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ c : ℝ, 0 ≤ c ∧
      Param.AtCounterexamples params (productionData H).Y fun L B =>
        residual H L B ≤ (64*price-1+ε L)*(productionData H).Y L B + remainder c L B) :
    JointBound (productionData H) price := by
  obtain ⟨ε,hε,c,hc,h⟩ := h
  refine ⟨ε,hε,c,hc,?_⟩
  filter_upwards [h] with L he
  intro C hC hprev B hB hY
  have hcard : Fintype.card Chamber = 6 := by decide
  rw [hcard]
  norm_num only [Nat.reducePow,Nat.cast_ofNat,Nat.reduceSub]
  exact (four_energies_le H L B).trans (he C hC hprev B hB hY)

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
