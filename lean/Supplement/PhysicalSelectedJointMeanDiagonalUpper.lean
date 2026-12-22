module

public import Supplement.PhysicalSelectedJointMeanOrientations
public import Supplement.PhysicalSelectedJointMeanDiagonalInputs

/-! Unconditional upper energy at each realized labelled middle diagonal.
Every selected fold and matching arm costs unit mass. The other active
positions cost the actual mass of the generic polarization law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance Sarkozy.Functional
  Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock
  Sarkozy.PartVRecords Sarkozy.Allocation Sarkozy.ClassData Sarkozy.MiddleRefinement Sarkozy.MiddleComparison
  Sarkozy.SignedComponents Sarkozy.SignedDecomp Sarkozy.FourierArithmetic Sarkozy.EnvelopeInputs Sarkozy.BracketEnergy
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityFibre ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "Fₗ" => blockLift paperM0 blocks paperTail

def MeanOrientationFits {J : Type} (σ : J → MeanSupport.Coarse) (j : J → Fin 2) :=
  ∀ a,σ a=.inactive ∨ σ a=.generic → j a=0

noncomputable def meanGenericMass (w : Target.Weil) (L : ℕ) : ScaleAtom L → ℝ
  | .inl (.inr b) => match blockSite b with
    | .inl i => 2*genericMeanWeight (jointFrame b i (blockNonempty w b))
    | .inr _ => 0
  | .inl (.inl _) | .inr _ => 0

noncomputable def meanOrientationMass (w : Target.Weil) {L : ℕ} (σ : ScaleAtom L → MeanSupport.Coarse) (a : ScaleAtom L) :=
  if σ a=.generic then meanGenericMass w L a else 1

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

theorem meanOrientedEnergy_off (left : Bool) (L : ℕ) (B : Finset ℤ) (σ : ScaleAtom L → MeanSupport.Coarse)
    (j : ScaleAtom L → Fin 2) (h : ¬MeanOrientationFits σ j) : meanOrientedEnergy U g H left L B σ j=0 := by
  classical
  unfold MeanOrientationFits at h
  push Not at h
  obtain ⟨a,hc,hj⟩ := h
  have hz : meanOrientedRecord U g H left L a (σ a) (j a)=0 := by
    rcases hc with he|he <;> simp only [he,meanOrientedRecord,ite_eq_right hj]
  unfold meanOrientedEnergy
  rw [tensorLaw_eq_zero_of_factor _ a hz]
  rfl

theorem mean_native_site (left : Bool) (L : ℕ) (b : Blk) (i : Fin 33) (hs : blockSite b=.inl i)
    (c : MeanSupport.Coarse) (h : c≠.inactive) (j : Fin 2) (hj : c=.generic → j=0) :
    let a : ScaleAtom L := .inl (.inr b)
    let K := meanOrientedRecord U g H left L a c j
    IsPositiveRecord K ∧ (∀ hv : 0 < totalVariation (lawDensity K),MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1) ∧
      mass K=(if c=.generic then meanGenericMass hW L a else 1) := by
  intro a K
  cases c with
  | inactive => exact False.elim (h rfl)
  | generic =>
    have hG := physical_generic_mean_moment hW b i
    simpa only [K,a,meanOrientedRecord,hj rfl,ite_true,selectedMeanLetter,hs,allocatedMeanLetter,actualMeanLetter,meanGenericMass] using hG
  | matching =>
    let M := physical_mean_diagonal_unit hW b i .S j (by decide) (by decide)
    simpa only [K,a,meanOrientedRecord,meanNativeDiagonal,hs,Bool.false_eq_true,ite_false,reduceCtorEq] using
      And.intro M.positive (And.intro M.moment M.mass_one)
  | fold =>
    let M := physical_mean_diagonal_unit hW b i .D (foldPat j) (by decide) (by decide)
    simpa only [K,a,meanOrientedRecord,meanNativeDiagonal,hs,ite_true,reduceCtorEq,ite_false] using
      And.intro M.positive (And.intro M.moment M.mass_one)

/-- The same production bound applies to every orientation and support.
The normalized diagonal's remaining upper price is explicit, up to the
common density-induction error. -/
theorem physical_mean_oriented_upper :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (left : Bool) (f : ScaleAtom L → Bool) (σ : ScaleAtom L → MeanSupport.Coarse) (j : ScaleAtom L → Fin 2),
      (activeMask f).Nonempty → MiddleSupport (activeMask f) → MeanSupport.Fits f σ → MeanOrientationFits σ j →
      |meanOrientedEnergy U g H left L B σ j| ≤
        (∏ a∈activeMask f,meanOrientationMass hW σ a)*
          ((1+scaleU blockScale M₀ Qc stageTau L)*((stepR (mods L) (activeMask f) 1:ℕ):ℝ)^decay*(productionData H).Y L B+
            c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  obtain ⟨c,hc,ht⟩ := physical_plain_small H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht,physicalPrefix_small U H] with L hL hmax
  intro C hC hi B hB hY left f σ j hn hm fit hj
  let E := activeMask f
  let K := fun a => meanOrientedRecord U g H left L a (σ a) (j a)
  have hsite (a : ScaleAtom L) (ha : a∈E) : IsPositiveRecord (K a) ∧
      (∀ hv : 0 < totalVariation (lawDensity (K a)),MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1) ∧
      mass (K a)=meanOrientationMass hW σ a := by
    have hσ : σ a≠.inactive := fun hh => Bool.noConfusion (((fit a).mp hh).symm.trans (mem_filter.mp ha).2)
    obtain ⟨b,i,rfl,hs⟩ := hm a ha
    exact mean_native_site U g H left L b i hs _ hσ _ (fun h => hj _ (Or.inr h))
  have hoff (a) (ha : a∉E) : K a=(productionData H).R.law paperTail L a := by
    have hf : f a=false := by
      cases h : f a with
      | false => rfl
      | true => exact False.elim (ha (mem_filter.mpr ⟨mem_univ a,h⟩))
    have hs := (fit a).mpr hf
    simp only [K,hs,hj a (Or.inl hs),meanOrientedRecord,ite_true]
  have hpre (t : PaperJt L) : Sum.inr t∉E := by
    intro h
    obtain ⟨b,i,impossible,_⟩ := hm _ h
    cases impossible
  have hp := hL C hC hi B hB hY E K hn (fun a ha => (hsite a ha).1) (fun a ha => (hsite a ha).2.1) hoff (hmax E hpre)
  have eq : selectionVariation L E K=∏ a∈E,meanOrientationMass hW σ a := by
    rw [selectionVariation,←prod_coe_sort E (meanOrientationMass hW σ)]
    apply prod_congr rfl
    intro a _
    exact (sum_abs_lawDensity_eq_mass _ (hsite a.val a.property).1.1).trans (hsite a.val a.property).2.2
  rw [eq] at hp
  exact hp

end Sarkozy.RecordInduction.Selected.Repair
