module

public import Supplement.PhysicalSelectedJointScalarOrientations

/-! The scalar completion at the conservative physical comparison schedule,
written without orientation variables and with factored conductor prices. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance Sarkozy.Functional
  Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock
  Sarkozy.PartVRecords Sarkozy.Allocation Sarkozy.ClassData Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.FourierArithmetic Sarkozy.DensityFibre ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail

noncomputable def scalarGrossShape {J : Type} [Fintype J] (z : J → ℝ) (k n : ℕ) := open Classical in
  (if k=0 ∧ 2≤n then (((wQ 12:ℝ)+(wQ 13:ℝ))/2)*secondSum z else 0)+
    (if OddFoldDegree k ∧ 1≤n then (1/4:ℝ)*firstSum z else 0)+
    (if EvenFoldDegree k then (pureFoldCostQ k:ℝ) else 0)

theorem scalarGrossShape_sum {J : Type} [Fintype J] [DecidableEq J] (σ : J → MeanSupport.Coarse)
    (z : matchingMask σ → ℝ) (k n : ℕ) :
    (∑ j∈meanOrientations σ,selectedGrossShape z (fun a => j a.val) k n)=
      (meanOrientations σ).card*scalarGrossShape z k n := by
  classical
  rw [scalarGrossShape,mul_add,mul_add]
  unfold selectedGrossShape
  rw [sum_add_distrib,sum_add_distrib]
  congr 1
  · congr 1
    · by_cases h : k=0 ∧ 2≤n
      · simpa only [ite_eq_left h] using matchingWordSum_orientations σ z
      · simp only [ite_eq_right h,sum_const_zero,mul_zero]
    · rw [sum_const,nsmul_eq_mul]
  · rw [sum_const,nsmul_eq_mul]

noncomputable def scalarResidualCoefficient (w : Target.Weil) {L : ℕ} (f : ScaleAtom L → Bool)
    (σ : ScaleAtom L → MeanSupport.Coarse) :=
  63*rawMeanPrice w σ*scalarGrossShape (relativeMatching w σ) (foldMask σ).card (matchingMask σ).card-commonMeanRate w f σ

private theorem sum_residual {T : Type} (S : Finset T) (g : T → ℝ) (gross α β : ℝ)
    (hs : (∑ t∈S,g t)=(S.card:ℝ)*gross) :
    (∑ t∈S,(63*(α*g t)-β))=(S.card:ℝ)*(63*α*gross-β) := by
  simp_rw [←mul_assoc]
  rw [sum_sub_distrib,←mul_sum,hs,sum_const,nsmul_eq_mul]
  ring

theorem scalarResidualCoefficient_sum (w : Target.Weil) {L : ℕ} (f : ScaleAtom L → Bool)
    (σ : ScaleAtom L → MeanSupport.Coarse) :
    (∑ j∈meanOrientations σ,physicalResidualRate (minimumComparisonRates w) L (f,σ,j))=
      (2:ℝ)^((foldMask σ).card+(matchingMask σ).card)*scalarResidualCoefficient w f σ := by
  calc
    _ = ((meanOrientations σ).card:ℝ)*scalarResidualCoefficient w f σ :=
      sum_residual (meanOrientations σ)
        (fun j => selectedGrossShape (relativeMatching w σ) (fun a => j a.val) (foldMask σ).card (matchingMask σ).card)
        _ (rawMeanPrice w σ) (commonMeanRate w f σ)
        (scalarGrossShape_sum σ (relativeMatching w σ) (foldMask σ).card (matchingMask σ).card)
    _ = _ := by
      apply congrArg (fun x : ℝ => x*scalarResidualCoefficient w f σ)
      exact_mod_cast meanOrientations_card σ

/-- A single surviving site contributes its true generic mass (if present)
and the square-step price of its own physical modulus. -/
noncomputable def scalarSiteFactor (w : Target.Weil) {L : ℕ} (σ : ScaleAtom L → MeanSupport.Coarse) (a : ScaleAtom L) :=
  meanOrientationMass w σ a*((leastSquare (mods L a):ℕ):ℝ)^decay

private theorem factored_mass_step (w : Target.Weil) {L : ℕ} (f : ScaleAtom L → Bool) (σ : ScaleAtom L → MeanSupport.Coarse)
    (j : ScaleAtom L → Fin 2) : physicalDiagramMass w L (f,σ,j)*physicalDiagramStep L (f,σ,j)=
      ∏ a∈activeMask f,scalarSiteFactor w σ a := by
  unfold physicalDiagramMass physicalDiagramStep scalarSiteFactor
  rw [stepR_rpow_eq_prod_coprime _ (crtModuli_pairwise blocks (paper_pairwise L)),prod_mul_distrib]

noncomputable def scalarCoarsePrice (w : Target.Weil) {L : ℕ} (f : ScaleAtom L → Bool)
    (σ : ScaleAtom L → MeanSupport.Coarse) :=
  (2:ℝ)^((foldMask σ).card+(matchingMask σ).card)*scalarResidualCoefficient w f σ*
    ∏ a∈activeMask f,scalarSiteFactor w σ a

noncomputable def physicalCoarseSeries (w : Target.Weil) (L : ℕ) := open Classical in
  ∑ f∈multiSiteSupports (ScaleAtom L),if CommonMiddleMask f then ∑ σ∈compatibleMeanChoices f,scalarCoarsePrice w f σ else 0

/-- Exact price at the minimum physical comparison schedule. Off-diagonal
pairs use their native two-cap average; densities, energies, and orientation
sums are absent from the scalar expression. -/
theorem physicalResidualPrice_eq_coarse (w : Target.Weil) (L : ℕ) :
    physicalResidualPrice (minimumComparisonRates w) L=physicalCoarseSeries w L := by
  classical
  rw [physicalResidualPrice,physicalMeanWords_sum,physicalCoarseSeries]
  apply sum_congr rfl
  intro f _
  split_ifs
  · apply sum_congr rfl
    intro σ _
    change (∑ j∈meanOrientations σ,physicalResidualRate (minimumComparisonRates w) L (f,σ,j)*
      physicalDiagramMass w L (f,σ,j)*physicalDiagramStep L (f,σ,j))=_
    simp_rw [mul_assoc,factored_mass_step]
    rw [←sum_mul,scalarResidualCoefficient_sum]
    rfl
  · rfl

theorem physicalScalarCompletion_of_coarse {w : Target.Weil} {free h J : ℝ}
    (hp : ∀ᶠ L in atTop,physicalCoarseSeries w L ≤ J) (hnum : free+J ≤ 64*h) :
    PhysicalScalarCompletion (minimumComparisonRates w) free h := by
  apply physicalScalarCompletion_of_price _ _ hnum
  simpa only [physicalResidualPrice_eq_coarse] using hp

end Sarkozy.RecordInduction.Selected.Repair
