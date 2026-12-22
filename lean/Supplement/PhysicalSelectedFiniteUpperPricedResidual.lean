module

public import Supplement.PhysicalSelectedFiniteUpperSignedResidual
public import Supplement.PhysicalSelectedFiniteUpperPublishedPrice
public import Supplement.PhysicalSelectedFiniteUpperGramPrice

/-! Charge the nonempty upper words against the actual changed envelope on
each side of the physical comparison. The two remaining positive energy
sums and the raw comparison Gram replacement have their original laws. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.MainTarget
  Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion
  Sarkozy.RecordInduction.Production Sarkozy.Variance Sarkozy.FirstStagePaper Sarkozy.MiddleRefinement
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.EnvelopeInputs Sarkozy.TheoremCBlock
  Sarkozy.BracketEnergy Sarkozy.Structured Sarkozy.DensityChain2 Sarkozy.FourierArithmetic ChosenMiddle
open Sarkozy.MiddleComparison Sarkozy.DensityChain Sarkozy.PaperFrame Sarkozy.RecordExpansion.Choice Sarkozy.IndexSupport
open Classical

set_option synthInstance.maxSize 1024
set_option maxRecDepth 16384
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1000000

local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

set_option linter.constructorNameAsVariable false

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A)
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) LedgerInputs.publishedChannels)

local notation "D" => productionData H

/-- At the Table 13 assignments, the gross diagonal minus the mean on its
own words costs at most 2.038254910798. Transferring that mean to its
physical envelope adds at most 0.000004532448 in the same energy units. -/
theorem signed_after_priced_mean (bmor : Target.BMOR) (anchor : StagePrice.AnchorCharges) :
    ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ Param.AtCounterexamples params (D).Y (fun L B => ∀ left : Bool,
      -63*changedEnergy H .comparison L B - changedEnergy H (side left) L B ≤
        2.038259443246*((1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B +
          c₀*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) +
        63*(uncreditedRawCost U g H left L B + excessCost U g H L B ((D).GB.N L) +
          ((1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B)*rawGramPrice U g H L) + remainder c₁ L B) := by
  obtain ⟨c₀,c₁,h₀,h₁,price⟩ := signed_after_published_credit U g H bmor anchor
  obtain ⟨c₂,h₂,mean⟩ := positiveUpper_le_mean U (sideInputs hW A g) H
  refine ⟨c₀,63*c₁+c₂,h₀,add_nonneg (mul_nonneg (by norm_num) h₁) h₂,?_⟩
  filter_upwards [price,mean] with L hp hm
  intro C hC hi B hB hY left
  let y := (1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B
  let e := c₀*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  have hy : 0 ≤ y := mul_nonneg (add_nonneg zero_le_one (scaleU_nonneg _ _ _ _ _))
    (Param.counterexample_pos params hC hY).le
  have he : 0 ≤ e := mul_nonneg (mul_nonneg h₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ B)
  have net := mul_le_mul_of_nonneg_right publishedUpperNet (add_nonneg hy he)
  have hgram : gramPrice H left L ≤ 0.000004532448 := by linarith only [gramPrice_le H anchor bmor left L]
  have transfer := (parityCredit_le U g H left L B)
  have hprice := hp C hC hi B hB hY left
  have hmean := hm C hC hi B hB hY left
  have rem_eq : remainder (63*c₁+c₂) L B = 63*remainder c₁ L B+remainder c₂ L B := by unfold remainder; ring
  rw [rem_eq]
  dsimp only [y,e] at net
  dsimp only [y,e] at hy he
  have ht := mul_le_mul_of_nonneg_left hgram hy
  linarith only [hprice,hmean,transfer,net,ht,he]

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
