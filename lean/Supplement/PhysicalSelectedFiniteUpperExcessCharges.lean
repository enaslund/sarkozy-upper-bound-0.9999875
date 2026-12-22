module

public import Supplement.PhysicalSelectedFiniteUpperExcessPrice
public import Supplement.PhysicalSelectedFiniteUpperExcessCaps
public import Supplement.PhysicalSelectedFiniteUpperRawGramParityPrice
import all Supplement.PhysicalSelectedFiniteUpperRawGramParityPrice
import all Supplement.PhysicalSelectedFiniteUpperRawGramPrice
import all Supplement.PhysicalSelectedFiniteUpperPublishedPrice
import all Supplement.PhysicalSelectedFiniteUpperGramPrice
import all Supplement.PhysicalSelectedFiniteUpperRawMoments

/-! Price the nonempty upper/complement comparison words by the selected
raw replacement rates and the certified complement subtotals. -/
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


private theorem scales_pos (L : ℕ) (a : ScaleAtom L) (e : ChangeType) :
    0≤fullChangePrice U g H L a e ∧ 0≤rawChangePrice U g H L a e := by
  have hf := (fullPacket_isPositive H L a e).1
  have hr := (rawChange_data U g H L a e).1.1
  exact ⟨mul_nonneg (TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg hf) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    mul_nonneg (TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg hr) (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩

private theorem same_upper (L : ℕ) (a : ScaleAtom L) (hu : a∈sites L) (e : ChangeType) :
    fullChangePrice U g H L a e=rawChangePrice U g H L a e := by
  have no : a∉middleSites L := fun h=>(mem_sdiff.mp (show a∈blockSites L \ sites L from h)).2 hu
  simp only [fullChangePrice,rawChangePrice,rawChange,ite_eq_right no,ite_eq_left hu]

private theorem scalar_upper (bmor : Target.BMOR) (L : ℕ) :
    (∑a∈sites L,fullChangePrice U g H L a .sym)≤0.008718625886 ∧
      (∑a∈sites L,fullChangePrice U g H L a .skew)≤0.002868387576 := by
  have eq (e : ChangeType) : (∑a∈sites L,fullChangePrice U g H L a e)=∑a∈sites L,rawChangePrice U g H L a e :=
    sum_congr rfl fun a ha=>same_upper U g H L a ha e
  rw [eq,eq]
  exact upper_sign_caps U g H bmor L

private theorem scalar_complement (L : ℕ) :
    (∑a∈univ \ sites L,fullChangePrice U g H L a .sym)≤0.000262727347 ∧
      (∑a∈univ \ sites L,fullChangePrice U g H L a .skew)≤0.982377323930 := by
  let F := physical H (summability H)
  let h := (atomPrices H (summability H)).remaining L
  have cap (a : ScaleAtom L) (e : ChangeType) : fullChangePrice U g H L a e≤compareCost F L a e := by
    have ha : 0≤decay := by norm_num [decay]
    have hs := hselF_of_parity (D) (prefix_pairwise (paper_pairwise L))
      (parity_blockPaperStandingAt _ decay ha recordIndex) (hsel_blockPaperStandingAt _ decay ha recordIndex) L a
    rw [fullChangePrice,full_mass U g H,sum_mul]
    exact sum_le_sum fun t _=>mul_le_mul_of_nonneg_left hs ((D).CL.πt_nonneg L a t e)
  have s : LedgerInputs.publishedChannels .sym≤0.000262727347 :=
    LedgerInputs.upper LedgerInputs.publishedChannels_enclosed .sym _ (by decide +kernel)
  have k : LedgerInputs.publishedChannels .skew≤0.982377323930 :=
    LedgerInputs.upper LedgerInputs.publishedChannels_enclosed .skew _ (by decide +kernel)
  have seteq : univ \ sites L=otherAtoms L := by ext a;simp [otherAtoms,sites]
  rw [seteq]
  exact ⟨(sum_le_sum (fun a _=>cap a .sym)).trans (h.1.trans s),(sum_le_sum (fun a _=>cap a .skew)).trans (h.2.1.trans k)⟩

private theorem reference_product (anchor : StagePrice.AnchorCharges) (L : ℕ) :
    (∏a : ScaleAtom L,(1+(D).GB.uprice L a)) ≤ 2.373590150086 := by
  let F := withAtomPrices (physical H (summability H)) (atomPrices H (summability H))
  obtain ⟨_,_,_,hU⟩ := StageCharges.bounds A hW hMR hFour F
  obtain ⟨_,_,_,hu⟩ := StagePrice.physicalTotals anchor StagePrice.reprice_le
  have lim : (D).GB.U₀≤(StagePrice.gramLog:ℝ) := hU.trans hu
  have q := (Sarkozy.DensityChain.prod_one_add_le_exp univ ((D).GB.uprice L)
    (fun a _=>BracketEnergy.uprice_nonneg (D) L a)).trans (Real.exp_le_exp.mpr (((D).GB.U₀_total L).trans lim))
  apply q.trans
  exact_mod_cast exp_cap StagePrice.gramLog 2.373590150086 (by decide +kernel)

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
