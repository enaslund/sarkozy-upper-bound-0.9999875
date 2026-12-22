module

public import Supplement.PhysicalSelectedFiniteUpperRawGramParityPrice
public import Supplement.PhysicalSelectedFiniteUpperGramPrice
public import Supplement.PhysicalSelectedJointBackground
public import Supplement.PhysicalSelectedJointRetained
import all Supplement.PhysicalSelectedFiniteUpperGramPrice
import all Supplement.PhysicalSelectedJointTruncation
import all Supplement.PhysicalSelectedFiniteUpperMean

/-! On the empty upper word the physical CP6 mean funds the full positive
Gram product with the matching increments on middle sites. The Gram
replacement is priced only on these sites. -/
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
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail

local notation "Fₗ" => blockLift paperM0 blocks paperTail
local notation "AtomLaw" => TheoremCBlock.AtomMeasure paperM0 blocks paperTail
open Sarkozy.DensityChain

noncomputable def middleIncrement (left : Bool) (L : ℕ) (a : ScaleAtom L) : AtomLaw L a :=
  if a∈middleSites L then retainedMeanIncrement H left L a else 0

noncomputable def basePositiveMean (left : Bool) (L : ℕ) (B : Finset ℤ) :=
  diagonalIntegral (tensorLaw fun a => (D).GB.N₀ L a+middleIncrement U g H left L a) (Fₗ L B)

private noncomputable def middleSiteCost (left : Bool) (L : ℕ) (a : ScaleAtom L) :=
  if a∈middleSites L then retainedMeanPrice H left L a else 0

private theorem middle_site_facts (left : Bool) (L : ℕ) (a : ScaleAtom L) :
    let Q := middleIncrement U g H left L a
    IsPositiveRecord Q ∧ mass Q ≤ LargeSums.incPrice (D) L a ∧ RecordMoment Q params.densityExponent ∧
      0≤ middleSiteCost U g H left L a ∧ mass Q*squareSitePrice L a≤ middleSiteCost U g H left L a := by
  let R := retainedMeanIncrement H left L a
  have hf := retainedMean_facts H left L a
  have pos := TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg hf.1.1
  have raw := hf.2.2.form_le (fun _ => 1)
  rw [form_one_one,form_one_one] at raw
  have cap := raw.trans (intervalIncrement_raw_price H left none L a)
  by_cases h : a∈middleSites L
  · simp only [middleIncrement,middleSiteCost,ite_eq_left h]
    exact ⟨hf.1,cap,retainedMean_moment U (sideInputs hW A g) H left L a,hp H left L a,le_rfl⟩
  · simp only [middleIncrement,middleSiteCost,ite_eq_right h]
    exact ⟨isPositiveRecord_zero,pos.trans cap,retained_zero_moment,le_rfl,by change 0*_≤(0:ℝ);rw [zero_mul]⟩

private theorem middle_product_price (left : Bool) (L : ℕ) :
    (∏a,(1+middleSiteCost U g H left L a)) ≤ 1.820310 := by
  apply (Sarkozy.DensityChain.prod_one_add_le_exp univ _ (fun a _ => (middle_site_facts U g H left L a).2.2.2.1)).trans
  have total : (∑a,middleSiteCost U g H left L a) ≤ 0.599006374343 := by
    simp only [middleSiteCost,←sum_filter,filter_mem_eq_inter,univ_inter]
    exact middle_prices H left L
  apply (Real.exp_le_exp.mpr total).trans
  exact_mod_cast exp_cap (0.599006374343:ℚ) 1.820310 (by decide +kernel)

attribute [local irreducible] sites blockSites middleSites base middleIncrement

set_option maxHeartbeats 180000 in
theorem base_form (left : Bool) (L : ℕ) (B : Finset ℤ) :
    diagonalIntegral (tensorLaw fun a => (D).GB.N L a+middleIncrement U g H left L a) (Fₗ L B)
      ≤ baseEnergy H (side left) L B := by
  let Q := middleIncrement U g H left L
  have hQ (a) : reservedCut.Positive (Q a) := by
    by_cases h : a∈middleSites L
    · simpa only [Q,middleIncrement,ite_eq_left h] using (retainedMean_facts H left L a).2.1
    · simpa only [Q,middleIncrement,ite_eq_right h] using Variance.positive_zero reservedCut
  have order := below_tensorLaw reservedCut (fun a => (D).GB.N L a+Q a) (base H (side left) L)
    (fun a => ((D).GB.bracket L a).left_positive.add (hQ a)) (fun a => by
      by_cases hm : a∈middleSites L
      · have hu : a∉sites L := (mem_sdiff.mp (show a∈blockSites L \ sites L from by simpa only [middleSites] using hm)).2
        have e : base H (side left) L a=(D).GB.N L a+intervalIncrement H left none L a := by
          cases left <;> simp only [base,side,Bool.false_eq_true,ite_false,ite_true,ite_eq_right hu] <;> rfl
        change reservedCut.Positive (_-_)
        rw [e]
        simp only [Q,middleIncrement,ite_eq_left hm,add_sub_add_left_eq_sub]
        exact (retainedMean_facts H left L a).2.2
      · simp only [Q,middleIncrement,ite_eq_right hm,add_zero]
        by_cases hu : a∈sites L
        · cases left <;> simp only [base,side,Bool.false_eq_true,ite_false,ite_true,ite_eq_left hu] <;> exact below_refl _ _
        · have b := interval_pos H left L a
          cases left <;> simp only [base,side,Bool.false_eq_true,ite_false,ite_true,ite_eq_right hu]
          all_goals change reservedCut.Positive ((_+_)-_);rw [add_sub_cancel_left];exact b)
  have h := order.form_le (barHalf (Fₗ L B))
  rw [form_barHalf_eq_diagonal,form_barHalf_eq_diagonal] at h
  exact h

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
