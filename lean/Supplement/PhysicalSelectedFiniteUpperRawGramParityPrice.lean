module

public import Supplement.PhysicalSelectedFiniteUpperGramParity
public import Supplement.PhysicalSelectedFiniteUpperRawGramPrice
import all Supplement.PhysicalSelectedFiniteUpperRawGramPrice
import all Supplement.PhysicalSelectedFiniteUpperPublishedPrice
import all Supplement.PhysicalSelectedFiniteUpperGramPrice

/-! Bound the raw comparison Gram replacement with its actual even parity.
The two upper signed prices and the four raw middle arms are summed separately. -/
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

private theorem upper_sign_caps (bmor : Target.BMOR) (L : ℕ) :
    (∑ a∈sites L,changePrice U g H L a .sym) ≤ 0.008718625886 ∧
    (∑ a∈sites L,changePrice U g H L a .skew) ≤ 0.002868387576 := by
  let I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
  have hu (u : UpperPrice.UpperBlock) : upperAtom L u∈sites L := mem_map.mpr ⟨u,mem_univ _,rfl⟩
  have h (u : UpperPrice.UpperBlock) := (atomPrices H (summability H)).upper L u
  have cap := UpperPrice.direct_prices (UpperPrice.BandPrimeCounts.of_bmor bmor).charges I.toFamily.localPrices
  simp only [sites,sum_map]
  constructor
  · apply (sum_le_sum fun u _ => (upper_change U g H L _ (hu u) .sym).trans (h u).1).trans
    exact (UpperPrice.upperSum_eq _).trans_le cap.1.le
  · apply (sum_le_sum fun u _ => (upper_change U g H L _ (hu u) .skew).trans (h u).2.1).trans
    exact (UpperPrice.upperSum_eq _).trans_le cap.2.le

private theorem double_arm_caps :
    Real.cosh (2*(PublishedMiddlePrice.x:ℝ)) ≤ 1.397183512906 ∧
    Real.sinh (2*(PublishedMiddlePrice.x:ℝ)) ≤ 0.975767271810 := by
  obtain ⟨c,s⟩ := fixedHypUpper
  have hx := Real.sinh_nonneg_iff.mpr (show 0≤(PublishedMiddlePrice.x:ℝ) by norm_num [PublishedMiddlePrice.x])
  rw [Real.cosh_two_mul,Real.sinh_two_mul]
  constructor
  · calc
      _ ≤ (1.094802154022619:ℝ)^2+0.445636350012616^2 := by gcongr
      _ ≤ _ := by norm_num
  · calc
      _ ≤ (2:ℝ)*0.445636350012616*1.094802154022619 := by gcongr
      _ ≤ _ := by norm_num

theorem rawGramPrice_le_parity (bmor : Target.BMOR) (anchor : StagePrice.AnchorCharges) (L : ℕ) :
    rawGramPrice U g H L ≤ 0.000003218579 := by
  let p := changePrice U g H L
  let K := (touchingEven (sites L)).filter (allowedRaw L)
  have hp := price_nonneg U g H L
  have mem (κ) (hk : κ∈K) : markedSites κ ⊆ blockSites L ∧ ¬Disjoint (markedSites κ) (sites L) ∧ Even (skewSites κ).card := by
    simp only [K,mem_filter,touchingEven,mem_univ,true_and] at hk
    refine ⟨?_,hk.1⟩
    intro a h
    cases he : κ a with
    | none => simp [markedSites,he] at h
    | some e =>
      have hit := hk.2 a e he
      exact hit.elim (fun z => sites_subset_blocks L z) fun z => (mem_sdiff.mp z.1).1
  have cost := touching_even_price_le (blockSites L) (sites L) (sites_subset_blocks L) K mem p hp
  have z : (∑a∈middleSites L,p a .sym)=0 := by
    apply sum_eq_zero
    intro a ha
    simp only [p,changePrice,rawChange,ite_eq_left ha,reduceCtorEq,ite_false]
    change 0*_=(0:ℝ)
    rw [zero_mul]
  have mid := middle_total U g H anchor L
  change (∑a∈middleSites L,(p a .sym+p a .skew)) ≤ _ at mid
  rw [sum_add_distrib,z,zero_add] at mid
  have sm : 0≤∑a∈middleSites L,p a .skew := sum_nonneg fun a _ => hp a _
  have su : 0≤∑a∈sites L,p a .skew := sum_nonneg fun a _ => hp a _
  have hc := Real.cosh_le_cosh.mpr (show |∑a∈middleSites L,p a .skew| ≤ |2*(PublishedMiddlePrice.x:ℝ)| by
    rw [abs_of_nonneg sm,abs_of_nonneg (sm.trans mid)];exact mid)
  have mm := hc.trans double_arm_caps.1
  have mo := (Real.sinh_le_sinh.mpr mid).trans double_arm_caps.2
  obtain ⟨u,v⟩ := upper_sign_caps U g H bmor L
  have uc := Real.cosh_le_cosh.mpr (show |∑a∈sites L,p a .skew| ≤ |(0.002868387576:ℝ)| by
    rw [abs_of_nonneg su,abs_of_nonneg (by norm_num)];exact v)
  have pe : Real.exp (∑a∈sites L,p a .sym)*Real.cosh (∑a∈sites L,p a .skew)-1 ≤ 0.00876145957973412 := by
    exact (sub_le_sub_right (mul_le_mul (Real.exp_le_exp.mpr u) uc (Real.cosh_pos _).le (Real.exp_pos _).le) 1).trans
      ((parityCap_le_published false).trans capsUpper.1)
  have po : Real.exp (∑a∈sites L,p a .sym)*Real.sinh (∑a∈sites L,p a .skew) ≤ 0.00289369013707264 :=
    (mul_le_mul (Real.exp_le_exp.mpr u) (Real.sinh_le_sinh.mpr v) (Real.sinh_nonneg_iff.mpr su) (Real.exp_pos _).le).trans
      ((parityCap_le_published true).trans capsUpper.2)
  have eNonneg : 0 ≤ Real.exp (∑a∈sites L,p a .sym)*Real.cosh (∑a∈sites L,p a .skew)-1 := by
    apply sub_nonneg.mpr
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (sum_nonneg fun a _ => hp a _)) (Real.one_le_cosh _)
  have oNonneg := mul_nonneg (Real.exp_pos (∑a∈sites L,p a .sym)).le (Real.sinh_nonneg_iff.mpr su)
  have first := mul_le_mul mm pe eNonneg (by norm_num)
  have second := mul_le_mul mo po oNonneg (by norm_num)
  change (∑κ∈K,∏a,priceSlot p a (κ a)) ≤
    Real.exp (∑a∈middleSites L,p a .sym)*Real.cosh (∑a∈middleSites L,p a .skew)*_+
    (Real.exp (∑a∈middleSites L,p a .sym)*Real.sinh (∑a∈middleSites L,p a .skew))*_ at cost
  rw [z,Real.exp_zero,one_mul,one_mul] at cost
  have hR := fixed_gram_factor H anchor
  unfold rawGramPrice
  simp_rw [raw_weight U g H]
  calc
    _ ≤ ((0.421374:ℝ)*0.000507024733)*(1.397183512906*0.00876145957973412+0.975767271810*0.00289369013707264) := by
      apply mul_le_mul hR (cost.trans (add_le_add first second)) _ (by norm_num)
      exact sum_nonneg fun κ _ => prod_nonneg fun a _ => by cases he : κ a with
        | none => exact zero_le_one
        | some e => exact hp a e
    _ ≤ _ := by norm_num

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
