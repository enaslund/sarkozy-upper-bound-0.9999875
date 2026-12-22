module

public import Supplement.PhysicalSelectedFiniteUpperGram
public import Supplement.PublishedBlockCharges
public import Supplement.BandPrimeCounts

/-! Outward pricing of the finite-upper Gram error on the selected records.
The first-stage charges bound the Gram error factor. The two finite-upper
sums use the direct certified caps, with the rest of the matching ledger
available only at the exterior coordinates. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Filter Finset Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordInduction.Production
  Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.BracketEnergy Sarkozy.DensityFibre
  Sarkozy.DensityChain2 Sarkozy.IndexSupport

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 12000
set_option linter.constructorNameAsVariable false

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily}
  (H : ComplementBounds (prefixOnly G) LedgerInputs.publishedChannels)

private theorem retained_le_interval (left : Bool) (L : ℕ) (a : ScaleAtom L) :
    retainedMeanPrice H left L a ≤ intervalIncrementPrice H left none L a := by
  have h := (retainedMean_facts H left L a).2.2.form_le (fun _ => 1)
  rw [form_one_one,form_one_one] at h
  exact (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
    (interval_record_conductor_price H left none L a)

private theorem hp (left : Bool) (L : ℕ) (a : ScaleAtom L) : 0 ≤ retainedMeanPrice H left L a :=
  mul_nonneg (TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (retainedMean_facts H left L a).1.1)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem middle_prices (left : Bool) (L : ℕ) :
    (∑ a ∈ blockSites L \ sites L,retainedMeanPrice H left L a) ≤ 0.599006374343 := by
  classical
  have sub : blockSites L \ sites L ⊆ otherAtoms L := by
    intro a ha
    exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp ha).2
  have hm : (∑ a ∈ otherAtoms L,intervalIncrementPrice H left none L a) ≤ LedgerInputs.publishedChannels .matching := by
    have h := (atomPrices H (summability H)).remaining L
    cases left
    · exact h.2.2.2
    · exact h.2.2.1
  have hd := LedgerInputs.upper LedgerInputs.publishedChannels_enclosed .matching 0.599006374343 (by decide +kernel)
  exact (sum_le_sum (fun a _ => retained_le_interval H left L a)).trans
    ((sum_le_sum_of_subset_of_nonneg sub (fun a _ _ => intervalIncrementPrice_nonneg H left none L a)).trans (hm.trans hd))

private theorem upper_prices (bmor : Target.BMOR) (left : Bool) (L : ℕ) :
    (∑ a ∈ sites L,retainedMeanPrice H left L a) ≤ 0.011587013462 := by
  have atSite (u : UpperPrice.UpperBlock) : retainedMeanPrice H left L (upperAtom L u) ≤
      I.toFamily.symPrice u.2.val + I.toFamily.skewPrice u.2.val := by
    apply (retained_le_interval H left L _).trans
    have h := (atomPrices H (summability H)).upper L u
    cases left
    · exact h.2.2.2
    · exact h.2.2.1
  have cap := UpperPrice.direct_prices (UpperPrice.BandPrimeCounts.of_bmor bmor).charges I.toFamily.localPrices
  rw [sites,sum_map]
  apply (sum_le_sum fun u _ => atSite u).trans
  rw [sum_add_distrib,UpperPrice.upperSum_eq,UpperPrice.upperSum_eq]
  linarith only [cap.1,cap.2]

open ChargeIntervals.Fixed in
private theorem exp_cap (x q : ℚ) (h : below (exp (pt x)) q = true) : Real.exp (x:ℝ) ≤ (q:ℝ) :=
  of_below (fits_exp (fits_point x)) h

private theorem fixed_gram_factor (anchor : StagePrice.AnchorCharges) :
    (productionData H).GB.Rerr ≤ (0.421374:ℝ)*0.000507024733 := by
  let F := withAtomPrices (physical H (summability H)) (atomPrices H (summability H))
  obtain ⟨_,hd,hv,hU⟩ := StageCharges.bounds A hW hMR hFour F
  obtain ⟨_,hd',hv',hu'⟩ := StagePrice.physicalTotals anchor StagePrice.reprice_le
  have hu : F.toData.GB.U₀ ≤ (StagePrice.gramLog:ℝ) := hU.trans hu'
  have hT := (StagePrice.scalar_bounds (P:=(StagePrice.stageLog:ℝ)) le_rfl hu
    F.toData.dT_nonneg F.toData.vT_nonneg (fun j => (hd j).trans hd') (fun j => (hv j).trans hv')).1
  have ht : Real.exp (StagePrice.stageLog:ℝ) * tagSeries F.toData.FS.dT F.toData.FS.vT ≤ 0.000507024733 := by
    apply hT.trans
    exact LedgerInputs.upper LedgerInputs.publishedChannels_enclosed .firstStage 0.000507024733 (by decide +kernel)
  have hscale : Real.exp (F.toData.GB.U₀-(StagePrice.stageLog:ℝ)) ≤ 0.421374 := by
    apply (Real.exp_le_exp.mpr (sub_le_sub_right hu _)).trans
    exact_mod_cast exp_cap (StagePrice.gramLog-StagePrice.stageLog) 0.421374 (by decide +kernel)
  have h := mul_le_mul hscale ht (mul_nonneg (Real.exp_nonneg _)
    (tagSeries_nonneg F.toData.dT_nonneg F.toData.vT_nonneg)) (by norm_num)
  rwa [←mul_assoc,←Real.exp_add,sub_add_cancel] at h

/-- First-stage replacement cost on the marked words, in the units of the
four-energy inequality. The division by 64 converts to the closing number. -/
theorem gramPrice_le (anchor : StagePrice.AnchorCharges) (bmor : Target.BMOR) (left : Bool) (L : ℕ) :
    gramPrice H left L / 64 ≤ 0.0000000708195 := by
  classical
  have p := marked_price_le_exp _ _ _ (sites_subset_blocks L) (fun a _ => hp H left L a)
    (middle_prices H left L) (upper_prices H bmor left L)
  have w0 : 0 ≤ ∑ f ∈ marked (blockSites L) (sites L),maskWeight (retainedMeanPrice H left L) f := by
    apply sum_nonneg
    intro f _
    exact prod_nonneg (fun a _ => ite_nonneg (hp H left L a) zero_le_one)
  have mid : Real.exp (0.599006374343:ℝ) ≤ 1.820310 := by
    exact_mod_cast exp_cap 0.599006374343 1.820310 (by decide +kernel)
  have up : Real.exp (0.011587013462:ℝ) ≤ 1.011654404 := by
    exact_mod_cast exp_cap 0.011587013462 1.011654404 (by decide +kernel)
  have hu : 0 ≤ Real.exp (0.011587013462:ℝ)-1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  have h := mul_le_mul (fixed_gram_factor H anchor)
    (p.trans (mul_le_mul mid (sub_le_sub_right up 1) hu (by norm_num))) w0 (by norm_num)
  rw [marked_weight _ _ _ (sites_subset_blocks L)] at h
  change gramPrice H left L ≤ _ at h
  linarith only [h]

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
