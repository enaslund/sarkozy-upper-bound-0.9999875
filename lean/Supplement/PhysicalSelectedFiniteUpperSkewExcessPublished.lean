module

public import Supplement.PhysicalSelectedFiniteUpperSkewExcessCharges
public import Supplement.PhysicalSelectedFiniteUpperMarkedExcess
public import Supplement.PhysicalSelectedFiniteUpperExcessPublished
import all Supplement.PhysicalSelectedFiniteUpperExcessPublished
import all Supplement.PhysicalSelectedFiniteUpperExcessCharges
import all Supplement.PhysicalSelectedFiniteUpperGramPrice

/-! A numerical bound for the physical excess on all nonempty upper words.
The charging argument only drops positive terms. No estimate of raw mass
is subtracted from an independent upper estimate. -/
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



private theorem marked_package (bmor : Target.BMOR) (L : ℕ) (b : ScaleAtom L → ℝ) (b1 : ∀a,1≤b a) :
    orientedSeries (sites L) b (fullChangePrice U g H L)-orientedSeries (sites L) b (rawChangePrice U g H L) ≤
      (∏a,b a)*0.001781087397 := by
  let p := fullChangePrice U g H L
  let r := rawChangePrice U g H L
  let S := sites L
  let out := univ \ S
  let E := fun t : Finset (ScaleAtom L)=>Real.exp (∑a∈t,p a .sym)*Real.cosh (∑a∈t,p a .skew)-1
  let O := fun t : Finset (ScaleAtom L)=>Real.exp (∑a∈t,p a .sym)*Real.sinh (∑a∈t,p a .skew)
  obtain ⟨dS,dA⟩ := signed_excess_caps U g H L
  have h := marked_excess_le S b p r (fun a e=>(scales_pos U g H L a e).2) (raw_price_le_full U g H L) b1
    (same_upper U g H L) 0.000262727347 0.122797165493 dS dA
  obtain ⟨us,ua⟩ := scalar_upper U g H bmor L
  obtain ⟨os,oa⟩ := scalar_complement U g H L
  have uNum := fixed_parity 0.008718625886 0.002868387576 0.008760893653 0.002893509279 (by decide +kernel) (by decide +kernel)
  have oNum := fixed_parity 0.000262727347 0.982377323930 0.523009071234 1.148490765435 (by decide +kernel) (by decide +kernel)
  have ap (t : Finset (ScaleAtom L)) : 0≤∑a∈t,p a .skew := sum_nonneg fun a _=>(scales_pos U g H L a .skew).1
  obtain ⟨ue,uo⟩ := parity_monotone us ua (ap S) uNum.1 uNum.2
  obtain ⟨oe,oo⟩ := parity_monotone os oa (ap out) oNum.1 oNum.2
  have epos : 0≤E S := sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp_iff.mpr (sum_nonneg fun a _=>(scales_pos U g H L a .sym).1)) (Real.one_le_cosh _))
  have opos : 0≤O S := mul_nonneg (Real.exp_pos _).le (Real.sinh_nonneg_iff.mpr (ap S))
  have ofull : Real.exp (∑a∈out,p a .sym)*Real.cosh (∑a∈out,p a .skew)≤1.523009071234 := by linarith only [oe]
  have de := add_le_add (mul_le_mul_of_nonneg_left ofull (by norm_num : (0:ℝ)≤0.000262727347))
    (mul_le_mul_of_nonneg_left oo (by norm_num : (0:ℝ)≤0.122797165493))
  have do' := add_le_add (mul_le_mul_of_nonneg_left oo (by norm_num : (0:ℝ)≤0.000262727347))
    (mul_le_mul_of_nonneg_left ofull (by norm_num : (0:ℝ)≤0.122797165493))
  have v := add_le_add (mul_le_mul de ue epos (by norm_num)) (mul_le_mul do' uo opos (by norm_num))
  refine h.trans (mul_le_mul_of_nonneg_left (v.trans ?_) (prod_nonneg fun a _=>zero_le_one.trans (b1 a)))
  norm_num

/-- All comparison words with a non-raw site, in the units of the physical
density induction. Multiplication by 63 gives their contribution in the
unnormalized joint allocation. -/
theorem excessPrice_le_marked (bmor : Target.BMOR) (anchor : StagePrice.AnchorCharges) (L : ℕ) :
    excessPrice U g H L ≤ 0.004227952027 := by
  let p := fullChangePrice U g H L
  let r := rawChangePrice U g H L
  let c := fun a=>1+(D).GB.uprice L a
  let val := fun (b : ScaleAtom L → ℝ)=>orientedSeries (sites L) b p-orientedSeries (sites L) b r
  have gram : val (fun _=>1)≤0.001781087397 := by
    simpa only [prod_const_one,one_mul] using marked_package U g H bmor L (fun _=>1) (fun _=>le_rfl)
  have pos (a : ScaleAtom L) : 1≤c a := le_add_of_nonneg_right (BracketEnergy.uprice_nonneg (D) L a)
  have bg := (marked_package U g H bmor L c pos).trans (mul_le_mul_of_nonneg_right (reference_product U g H anchor L) (by norm_num))
  have non : 0≤val (fun _=>1) := by
    rw [show val (fun _=>1)=_ from (excess_series U g H L (fun _=>1)).symm]
    apply sum_nonneg
    intro o _
    rw [reserved_one]
    unfold RecordMixture.partialWeight
    apply prod_nonneg
    intro a _
    cases ht : o a with
    | none => exact zero_le_one
    | some t => exact mul_nonneg (TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (signedChannel_data U g H L a t).1.1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [excessPrice_eq]
  change (D).GB.Rerr*val (fun _=>1)+val c≤_
  refine (add_le_add (mul_le_mul (fixed_gram_factor H anchor) gram non (by norm_num)) bg).trans ?_
  norm_num

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
