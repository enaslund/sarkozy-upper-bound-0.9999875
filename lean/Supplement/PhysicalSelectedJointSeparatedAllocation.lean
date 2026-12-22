module

public import Supplement.PhysicalSelectedJointDiagramSums

/-! The signed CP6 comparison and the separate scalar completion which
suffice at the physical endpoint. Every common middle diagonal and its
aggregate production error have already been estimated. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance Sarkozy.Functional
  Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock
  Sarkozy.PartVRecords Sarkozy.Allocation Sarkozy.ClassData Sarkozy.FourierArithmetic Sarkozy.DensityFibre ChosenMiddle
open scoped Topology

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

/-- An operator-free statement about the explicit square-step prices of the
chosen diagrams and the scalar free comparison charge. -/
def PhysicalScalarCompletion {w : Target.Weil} (R : PhysicalComparisonRates w) (free h : ℝ) : Prop :=
  ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ ∀ᶠ L in atTop,
    free+(1+scaleU blockScale M₀ Qc stageTau L)*physicalResidualPrice R L ≤ 64*h+e L

/-- A fixed scalar upper bound suffices for the asymptotic completion. -/
theorem physicalScalarCompletion_of_price {w : Target.Weil} (R : PhysicalComparisonRates w) {free h J : ℝ}
    (hp : ∀ᶠ L in atTop,physicalResidualPrice R L ≤ J) (hg : free+J ≤ 64*h) : PhysicalScalarCompletion R free h := by
  let e := fun L => scaleU blockScale M₀ Qc stageTau L*J
  have ht := (tendsto_scaleU_stage (M0:=M₀) (Qcl:=Qc) (by norm_num [blockScale] : 1 ≤ blockScale)).mul_const J
  refine ⟨e,?_,?_⟩
  · simpa only [e,zero_mul] using ht
  · filter_upwards [hp] with L hL
    have H := mul_le_mul_of_nonneg_left hL (add_nonneg zero_le_one (scaleU_nonneg blockScale M₀ Qc stageTau L))
    change _ ≤ 64*h+scaleU blockScale M₀ Qc stageTau L*J
    linarith only [H,hg]

/-- The scalar completion also bounds all error multipliers. Its square-step
inflation and each individual conductor price are at least one. -/
private theorem mass_bounded {w : Target.Weil} (R : PhysicalComparisonRates w) {free h : ℝ}
    (H : PhysicalScalarCompletion R free h) :
    ∃ M : ℝ,0 ≤ M ∧ ∀ᶠ L in atTop,physicalResidualMass R L ≤ M := by
  obtain ⟨e,he,hg⟩ := H
  refine ⟨max 0 (64*h+1-free),le_max_left ..,?_⟩
  filter_upwards [hg,he.eventually_lt_const (by norm_num : (0:ℝ)<1)] with L hL hx
  have hm := physicalResidualMass_le_price R L
  have hP := (physicalResidualMass_nonneg R L).trans hm
  have hu := mul_nonneg (scaleU_nonneg blockScale M₀ Qc stageTau L) hP
  exact (le_max_right (0:ℝ) _).trans' (by linarith only [hL,hx,hm,hu])

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
local notation "Native" => signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)
variable (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

/-- The remaining signed-envelope comparison before subtracting the four
middle mean families. Only the complementary mean and the selected singleton
credit appear on this side of the separation. -/
def PhysicalSignedComparison (spectral : Bool) (R : PhysicalComparisonRates hW) (free : ℝ) : Prop :=
  ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ ∃ c : ℝ,0 ≤ c ∧
    Param.AtCounterexamples params (productionData H).Y fun L B =>
      63*singletonExteriorLoss U H L B-(physicalRemainingMean U g H spectral true L B+physicalRemainingMean U g H spectral false L B)/2+
        (1+scaleU blockScale M₀ Qc stageTau L)*retainedBackgroundPrice H L*(productionData H).Y L B ≤
        63*(physicalGrossEnergy U g H R true L B+physicalGrossEnergy U g H R false L B)/2+
          (free+e L)*(productionData H).Y L B+remainder c L B

private theorem combine_prices {X carryL carryR M₁ M₂ F₁ F₂ G₁ G₂ bg price main Y free e d bound er r r' : ℝ}
    (hm₁ : carryL+M₁ ≤ F₁) (hm₂ : carryR+M₂ ≤ F₂)
    (hg₁ : 63*G₁-M₁ ≤ price*(main*Y)+er) (hg₂ : 63*G₂-M₂ ≤ price*(main*Y)+er)
    (hc : 63*X-(carryL+carryR)/2+bg ≤ 63*(G₁+G₂)/2+(free+e)*Y+r)
    (hs : (free+main*price)*Y ≤ (64*bound+d)*Y) (he : er ≤ r') :
    63*X-(F₁+F₂)/2+bg ≤ (64*bound+(e+d))*Y+(r+r') := by
  linarith only [hm₁,hm₂,hg₁,hg₂,hc,hs,he]

/-- All selected mean and positive diagonal pricing follows from the signed
comparison and an independent scalar series upper bound. -/
theorem actual_four_family_allocation (spectral : Bool) (R : PhysicalComparisonRates hW) (free h : ℝ)
    (hsigned : PhysicalSignedComparison U g H spectral R free) (hscalar : PhysicalScalarCompletion R free h) :
    VarianceAllocationWithLoss U H (singletonExteriorLoss U H) (fourFamilyMeanCredit U g H spectral) h := by
  obtain ⟨v,hv,c,hc,hs⟩ := hsigned
  obtain ⟨M,hM,hlim⟩ := mass_bounded R hscalar
  obtain ⟨u,hu,hgate⟩ := hscalar
  obtain ⟨r,hr,hR⟩ := physical_diagram_residual_upper U g H R
  refine ⟨fun L => v L+u L,by simpa only [add_zero] using hv.add hu,c+M*r,add_nonneg hc (mul_nonneg hM hr),?_⟩
  filter_upwards [hs,hR,hlim,hgate,eventually_ge_atTop 1] with L hL vL mL gL hpos
  intro C hC hi B hB hY
  have hY₀ := (Param.counterexample_pos params hC hY).le
  have hpow : (L:ℝ)^(-(1/250:ℝ)) ≤ (L:ℝ)^(-cancellationDecay) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos) (by norm_num [cancellationDecay])
  have herr : physicalResidualMass R L*(r*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) ≤ remainder (M*r) L B := by
    calc _ ≤ M*(r*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) := mul_le_mul_of_nonneg_right mL
              (mul_nonneg (mul_nonneg hr (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _))
         _ = (M*r)*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (mul_nonneg hM hr)) (density_nonneg _ _)
  rw [JointClosing.remainder_add]
  exact combine_prices (physicalDiagramMean_le U g H spectral true L B) (physicalDiagramMean_le U g H spectral false L B)
    (vL C hC hi B hB hY true) (vL C hC hi B hB hY false) (hL C hC hi B hB hY) (mul_le_mul_of_nonneg_right gL hY₀) herr

variable (K : ComplementBounds (prefixOnly (blockRefinement (refinementOfMiddle
  (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
  (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g))))) d)

/-- The signed test-set comparison and the entirely scalar completion at
the endpoint's actual block-restricted refinement. -/
def SeparatedPhysicalBlockBound (spectral : Bool) (h : ℝ) : Prop :=
  let P := transferSingletonBounds U g (blockRefinement_middle Native) K
  ∃ R : PhysicalComparisonRates hW,∃ free : ℝ,PhysicalSignedComparison U g P spectral R free ∧ PhysicalScalarCompletion R free h

theorem fourFamilyExteriorBlockBound_of_separated {spectral : Bool} {h : ℝ}
    (hs : SeparatedPhysicalBlockBound U g K spectral h) : FourFamilyExteriorBlockBound U g K spectral h := by
  obtain ⟨R,free,hc,hg⟩ := hs
  exact actual_four_family_allocation U g _ spectral R free h hc hg

end Sarkozy.RecordInduction.Selected.Repair
