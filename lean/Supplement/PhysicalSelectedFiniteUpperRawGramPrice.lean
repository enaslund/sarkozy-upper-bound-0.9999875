module

public import Supplement.PhysicalSelectedFiniteUpperGramSupports
public import Supplement.PhysicalSelectedFiniteUpperPublishedPrice
import all Supplement.PhysicalSelectedFiniteUpperRawMoments
import all Supplement.PhysicalSelectedFiniteUpperGramPrice
public import Supplement.PhysicalSelectedFiniteUpperPacketFactors

/-! Bound the conductor cost of replacing the first-stage background on the
positive, sign-labelled raw comparison words with nonempty upper support. -/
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

private noncomputable def changePrice (L : ℕ) (a : ScaleAtom L) (e : ChangeType) :=
  mass (rawChange H L a e)*squareSitePrice L a

private theorem price_nonneg (L : ℕ) (a : ScaleAtom L) (e : ChangeType) :
    0 ≤ changePrice U g H L a e :=
  mul_nonneg (TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (rawChange_data U g H L a e).1.1)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem raw_weight (L : ℕ) (κ : ScaleAtom L → Option ChangeType) :
    (∏a∈markedSites κ,rawSpectatorPrice U g H L κ a) = ∏a,priceSlot (changePrice U g H L) a (κ a) := by
  calc
    _ = ∏a∈markedSites κ,priceSlot (changePrice U g H L) a (κ a) := by
      apply prod_congr rfl
      intro a ha
      cases h : κ a with
      | none => simp [markedSites,h] at ha
      | some e => simp only [rawSpectatorPrice,rawSpectator,h,priceSlot,changePrice,squareSitePrice]
    _ = _ := prod_subset (subset_univ _) fun a _ ha => by
      cases h : κ a with
      | none => rfl
      | some e => exact False.elim (ha (by simp [markedSites,h]))

private theorem upper_change (L : ℕ) (a : ScaleAtom L) (hu : a∈sites L) (e : ChangeType) :
    changePrice U g H L a e ≤ ∑ t,(D).CL.π L a t e := by
  have hm : a∉middleSites L := fun h => (mem_sdiff.mp (show a∈blockSites L \ sites L from h)).2 hu
  have ha : 0 ≤ decay := by norm_num [decay]
  have hs := hselF_of_parity (D) (prefix_pairwise (paper_pairwise L))
    (parity_blockPaperStandingAt _ decay ha recordIndex) (hsel_blockPaperStandingAt _ decay ha recordIndex) L a
  simp only [changePrice,rawChange,ite_eq_right hm,ite_eq_left hu,full_mass,sum_mul]
  exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left hs ((D).CL.πt_nonneg L a t e)

private theorem upper_total (bmor : Target.BMOR) (L : ℕ) :
    (∑ a∈sites L,(changePrice U g H L a .sym+changePrice U g H L a .skew)) ≤ 0.011587013462 := by
  let I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
  let π := (D).CL.π L
  have atSite (u : UpperPrice.UpperBlock) : changePrice U g H L (upperAtom L u) .sym+
      changePrice U g H L (upperAtom L u) .skew ≤ I.toFamily.symPrice u.2.val + I.toFamily.skewPrice u.2.val := by
    have hu : upperAtom L u∈sites L := mem_map.mpr ⟨u,mem_univ _,rfl⟩
    have hs := (atomPrices H (summability H)).upper L u
    exact add_le_add ((upper_change U g H L _ hu .sym).trans hs.1) ((upper_change U g H L _ hu .skew).trans hs.2.1)
  have cap := UpperPrice.direct_prices (UpperPrice.BandPrimeCounts.of_bmor bmor).charges I.toFamily.localPrices
  rw [sites,sum_map]
  apply (sum_le_sum fun u _ => atSite u).trans
  rw [sum_add_distrib,UpperPrice.upperSum_eq,UpperPrice.upperSum_eq]
  linarith only [cap.1,cap.2]

attribute [local irreducible] physicalArmCharge

private theorem middle_total (anchor : StagePrice.AnchorCharges) (L : ℕ) :
    (∑ a∈middleSites L,(changePrice U g H L a .sym+changePrice U g H L a .skew)) ≤ 2*(PublishedMiddlePrice.x:ℝ) := by
  let f := fun a => changePrice U g H L a .sym+changePrice U g H L a .skew
  have mid (b : Blk) (hm : blockEmbedding L b∈middleSites L) :
      f (blockEmbedding L b)=2*physicalArmCharge hW b := by
    have hm₁ := (fourArms_data hW L _ hm).2.2
    simp only [f,changePrice,rawChange,ite_eq_left hm,reduceCtorEq,ite_false,ite_true,hm₁]
    change 0*_+4*(meanMatchingResources hW 0 (blockInjection 0 b)).1*squareSitePrice 0 (blockInjection 0 b)=_
    unfold physicalArmCharge
    ring
  have sub : middleSites L ⊆ blockSites L := sdiff_subset
  let off := fun a => if a∈middleSites L then f a else 0
  have same : (∑a∈middleSites L, f a)=∑a∈blockSites L,off a := by
    simp only [off,←sum_filter]
    exact congrArg (fun s => ∑a∈s,f a) (by ext a; simp only [mem_filter]; exact ⟨fun h => ⟨sub h,h⟩,And.right⟩)
  change (∑a∈middleSites L, f a) ≤ _
  rw [same,blockSites,sum_map]
  have single (b : Blk) : off (blockEmbedding L b) ≤ 2*physicalArmCharge hW b := by
    by_cases h : blockEmbedding L b∈middleSites L
    · exact (ite_eq_left h).le.trans_eq (mid b h)
    · simpa only [off,ite_eq_right h] using mul_nonneg (by norm_num : 0≤(2:ℝ)) (charge_positive hW b).1
  apply (sum_le_sum fun b _ => single b).trans
  rw [←mul_sum]
  have hx := (PublishedMiddlePrice.verified_charges hW anchor).1
  simp only [physicalMiddleTotals] at hx
  exact mul_le_mul_of_nonneg_left hx (by norm_num)

/-- The raw comparison pays the conductor error on words meeting the finite
upper support. Completion of both sign choices gives a uniform upper bound. -/
theorem rawGramPrice_le (bmor : Target.BMOR) (anchor : StagePrice.AnchorCharges) (L : ℕ) :
    rawGramPrice U g H L ≤ 0.000005908479 := by
  let K := (touchingEven (sites L)).filter (allowedRaw L)
  let p := changePrice U g H L
  let t := fun a => p a .sym+p a .skew
  have hp := price_nonneg U g H L
  have mem (κ) (hk : κ∈K) : markedSites κ ⊆ blockSites L ∧ ¬Disjoint (markedSites κ) (sites L) := by
    simp only [K,mem_filter,touchingEven,mem_univ,true_and] at hk
    refine ⟨?_,hk.1.1⟩
    intro a h
    cases he : κ a with
    | none => simp [markedSites,he] at h
    | some e =>
      have hit := hk.2 a e he
      exact hit.elim (fun x => sites_subset_blocks L x) fun h => (mem_sdiff.mp h.1).1
  have h := touching_price_le (sites_subset_blocks L) K mem p hp
  have ht a : 0 ≤ t a := add_nonneg (hp a .sym) (hp a .skew)
  have prodmid := Sarkozy.DensityChain.prod_one_add_le_exp (middleSites L) t (fun a _ => ht a)
  have produp := Sarkozy.DensityChain.prod_one_add_le_exp (sites L) t (fun a _ => ht a)
  have hm := prodmid.trans (Real.exp_le_exp.mpr (middle_total U g H anchor L))
  have hu := produp.trans (Real.exp_le_exp.mpr (upper_total U g H bmor L))
  have m : Real.exp (2*(PublishedMiddlePrice.x:ℝ)) ≤ 2.372950785 := by
    exact_mod_cast exp_cap (2*PublishedMiddlePrice.x) 2.372950785 (by decide +kernel)
  have u : Real.exp (0.011587013462:ℝ) ≤ 1.011654403 := by
    exact_mod_cast exp_cap (0.011587013462:ℚ) 1.011654403 (by decide +kernel)
  have pos : 0 ≤ (∏ a∈sites L,(1+t a))-1 :=
    sub_nonneg.mpr (one_le_prod₀ (fun a _ => le_add_of_nonneg_right (ht a)))
  have bound := h.trans (mul_le_mul (hm.trans m) (sub_le_sub_right (hu.trans u) 1) pos (by norm_num))
  have hR := fixed_gram_factor H anchor
  unfold rawGramPrice
  simp_rw [raw_weight U g H]
  calc
    _ ≤ ((0.421374:ℝ)*0.000507024733)*(2.372950785*(1.011654403-1)) := by
      apply mul_le_mul hR bound _ (by norm_num)
      exact sum_nonneg fun κ _ => prod_nonneg fun a _ => by cases he : κ a with
        | none => exact zero_le_one
        | some e => exact hp a e
    _ ≤ _ := by norm_num

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
