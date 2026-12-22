module

public import Supplement.PhysicalSelectedFiniteUpperGramPrice
public import Supplement.PhysicalSelectedFiniteUpperParity

/-! Two ways to spend the same finite-upper mean in the physical closing
inequality. The direct signed transfer and the positive-word allocation may
be chosen separately at each counterexample, with no double counting. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Filter Finset Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordInduction.Production
  Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityFibre Sarkozy.IndexSupport Sarkozy.DensityChain2
open scoped Topology

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (S : MiddleSideInputs hW A ChosenMiddle.prices)
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S))) LedgerInputs.publishedChannels)
local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

/-- The mean-credit route keeps the actual even CP4 comparison words at
coefficient 63 and deducts the positive upper-triggered words on both sides.
The constant is in the unscaled four-energy units. -/
noncomputable def positiveResidual (L : ℕ) (B : Finset ℤ) :=
  63 * (energyFirst (productionData H).FS.lam Fₗ L B - baseEnergy H .comparison L B) -
    (baseEnergy H .left L B + baseEnergy H .right L B)/2 - 63 * changedEnergy H .comparison L B -
    (retainedUpper H true true L B + retainedUpper H true false L B)/2 +
    (1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B*(64*0.0000000708195)

private theorem mean_paid (anchor : StagePrice.AnchorCharges) (bmor : Target.BMOR) :
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y fun L B =>
      ∀ left : Bool, retainedUpper H true left L B -
        (((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B)*(64*0.0000000708195) + remainder c L B)
        ≤ changedEnergy H (side left) L B := by
  obtain ⟨c,hc,h⟩ := positiveUpper_le_mean U S H
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with L hl
  intro C hC hind B hB hY left
  have base : 0 ≤ (1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B :=
    mul_nonneg (by linarith only [scaleU_nonneg blockScale M₀ Qc stageTau L]) (Param.counterexample_pos params hC hY).le
  have hprice := gramPrice_le H anchor bmor left L
  have p : gramPrice H left L ≤ 64*0.0000000708195 := by linarith only [hprice]
  exact (sub_le_sub_left (add_le_add (mul_le_mul_of_nonneg_left p base) le_rfl) _).trans (hl C hC hind B hB hY left)

private theorem decompose (L : ℕ) (B : Finset ℤ) :
    63 * (energyFirst (productionData H).FS.lam Fₗ L B - energyComparison (productionData H).CL.ν Fₗ L B) -
      (energyMean Fₗ (productionData H).ME.ML L B + energyMean Fₗ (productionData H).ME.MR L B)/2 =
      63 * (energyFirst (productionData H).FS.lam Fₗ L B - baseEnergy H .comparison L B) -
      (baseEnergy H .left L B + baseEnergy H .right L B)/2 - 63 * changedEnergy H .comparison L B -
      (changedEnergy H .left L B + changedEnergy H .right L B)/2 := by
  unfold energyComparison energyMean
  rw [form_barHalf_eq_diagonal,form_barHalf_eq_diagonal,form_barHalf_eq_diagonal]
  change 63*(_ - diagonalIntegral (tensorLaw (full H .comparison L)) _) -
    (diagonalIntegral (tensorLaw (full H .left L)) _ + diagonalIntegral (tensorLaw (full H .right L)) _)/2 = _
  unfold baseEnergy changedEnergy
  simp only [diagonalIntegral_sub]
  ring

/-- Sufficient residual at a given joint price. The minimum spends the upper
mean once. The physical Gram error and the parity-restricted support expansion
have already been proved. -/
theorem jointBound_of_upper_allocation (anchor : StagePrice.AnchorCharges) (bmor : Target.BMOR) (price : ℝ)
    (h : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ c : ℝ, 0 ≤ c ∧
      Param.AtCounterexamples params (productionData H).Y fun L B =>
        min (residual H L B) (positiveResidual U S H L B) ≤
          (64*price-1+ε L)*(productionData H).Y L B + remainder c L B) :
    JointBound (productionData H) price := by
  obtain ⟨ε,hε,c,hc,h⟩ := h
  obtain ⟨c',hc',p⟩ := mean_paid U S H anchor bmor
  refine ⟨ε,hε,c+c',add_nonneg hc hc',?_⟩
  filter_upwards [h,p] with L hl pl
  intro C hC hind B hB hY
  have hl := hl C hC hind B hB hY
  have pl := pl C hC hind B hB hY
  have ql := pl true
  have qr := pl false
  change _ ≤ changedEnergy H .left L B at ql
  change _ ≤ changedEnergy H .right L B at qr
  have he := decompose U S H L B
  have hcpos : 0 ≤ remainder c' L B := mul_nonneg (mul_nonneg hc' (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  have hcard : Fintype.card Chamber = 6 := by decide
  rw [hcard]
  norm_num only [Nat.reducePow,Nat.cast_ofNat,Nat.reduceSub]
  rw [show remainder (c+c') L B = remainder c L B + remainder c' L B by unfold remainder; ring]
  by_cases hs : residual H L B ≤ positiveResidual U S H L B
  · rw [min_eq_left hs] at hl
    linarith only [four_energies_le H L B,hl,hcpos]
  · rw [min_eq_right (le_of_not_ge hs)] at hl
    unfold positiveResidual at hl
    linarith only [he,ql,qr,hl]

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
