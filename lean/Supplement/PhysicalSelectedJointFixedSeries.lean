module

public import Supplement.PhysicalSelectedJointScalarPolar
public import Supplement.PhysicalSelectedJointScalarSupports

/-! The exact middle comparison series for the conservative price schedule
is independent of the density-induction scale. -/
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

private theorem block_product {P B T : Type} [Fintype P] [Fintype B] [Fintype T]
    (x : (P ⊕ B) ⊕ T → ℝ) (hp : ∀ p,x (.inl (.inl p))=1) (ht : ∀ t,x (.inr t)=1) :
    (∏ a,x a)=∏ b,x (.inl (.inr b)) := by
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [hp,ht,prod_const_one,one_mul,mul_one]

private theorem matching_extend (L : ℕ) (s : Blk → MeanSupport.Coarse) :
    matchingMask (extendMiddle L s)=(matchingMask s).map (blockInjection L) :=
  colourSites_extend L s (fun c => c=.matching) (by decide)

private theorem fold_extend (L : ℕ) (s : Blk → MeanSupport.Coarse) :
    foldMask (extendMiddle L s)=(foldMask s).map (blockInjection L) :=
  colourSites_extend L s (fun c => c=.fold) (by decide)

private def genericSites {J : Type} [Fintype J] (s : J → MeanSupport.Coarse) := univ.filter fun a => s a=.generic

private theorem generic_count {J : Type} [Fintype J] (s : J → MeanSupport.Coarse) :
    MeanSupport.coarseCount (coarseFlag s) s .generic=(genericSites s).card := by
  apply congrArg card
  ext a
  simp only [coarseFlag,genericSites,mem_filter,mem_univ,true_and,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq]
  cases h : s a <;> simp

private theorem extension_pure (L : ℕ) (s : Blk → MeanSupport.Coarse) :
    meanPureMask (coarseFlag (extendMiddle L s)) (extendMiddle L s)=decide ((genericSites s).card=0) := by
  unfold meanPureMask
  rw [generic_count]
  have h : genericSites (extendMiddle L s)=(genericSites s).map (blockInjection L) :=
    colourSites_extend L s (fun c => c=.generic) (by decide)
  rw [h,card_map]

private theorem extension_raw_fold (w : Target.Weil) (L : ℕ) (s : Blk → MeanSupport.Coarse) :
    foldRawPrice w (extendMiddle L s)=∏ b,if s b=.fold then (meanMatchingResources w 0 (blockInjection 0 b)).1 else 1 :=
  block_product _ (fun _ => rfl) (fun _ => rfl)

private theorem extension_raw_matching (w : Target.Weil) (L : ℕ) (s : Blk → MeanSupport.Coarse) :
    meanMatchingProduct w L (extendMiddle L s) true=∏ b,if s b=.matching then (meanMatchingResources w 0 (blockInjection 0 b)).2 else 1 := by
  simp only [meanMatchingProduct,ite_true,add_zero]
  exact block_product _ (fun _ => rfl) (fun _ => rfl)

private theorem extension_polar_matching (w : Target.Weil) (L : ℕ) (s : Blk → MeanSupport.Coarse) :
    polarMatchingProduct w (extendMiddle L s)=∏ b,if s b=.matching then meanAddWeight w 0 (blockInjection 0 b) else 1 :=
  block_product _ (fun _ => rfl) (fun _ => rfl)

noncomputable def fixedMatchingRatio (w : Target.Weil) (b : Blk) :=
  (meanMatchingResources w 0 (blockInjection 0 b)).1/(meanMatchingResources w 0 (blockInjection 0 b)).2

private theorem extension_ratio_sum (w : Target.Weil) (L : ℕ) (s : Blk → MeanSupport.Coarse) (p : ℝ → ℝ) :
    (∑ a : matchingMask (extendMiddle L s),p (relativeMatching w (extendMiddle L s) a))=
      ∑ b∈matchingMask s,p (fixedMatchingRatio w b) := by
  let r (a : ScaleAtom L) := (meanMatchingResources w L a).1/(meanMatchingResources w L a).2
  change (∑ a : matchingMask (extendMiddle L s),p (r a.val))=_
  rw [sum_coe_sort (matchingMask (extendMiddle L s)) (fun a => p (r a)),matching_extend,sum_map]
  rfl

private theorem extension_site_price (w : Target.Weil) (L : ℕ) (s : Blk → MeanSupport.Coarse) :
    (∏ a∈activeMask (coarseFlag (extendMiddle L s)),scalarSiteFactor w (extendMiddle L s) a)=
      ∏ b∈coarseSites s,scalarSiteFactor w (extendMiddle 0 s) (blockInjection 0 b) := by
  rw [mask_of_flag,coarseSites_extend,prod_map]
  rfl

/-- The price of a fixed assignment, including its marked-pair mean and
its individual generic masses, is identical at every scale. -/
theorem scalarCoarsePrice_extend (w : Target.Weil) (L M : ℕ) (s : Blk → MeanSupport.Coarse) :
    scalarCoarsePrice w (coarseFlag (extendMiddle L s)) (extendMiddle L s)=
      scalarCoarsePrice w (coarseFlag (extendMiddle M s)) (extendMiddle M s) := by
  classical
  let z (N) := relativeMatching w (extendMiddle N s)
  have h₁ (N) : firstSum (z N)=∑ b∈matchingMask s,fixedMatchingRatio w b :=
    extension_ratio_sum w N s id
  have h₂ (N) : secondSum (z N)=((∑ b∈matchingMask s,fixedMatchingRatio w b)^2-
      ∑ b∈matchingMask s,(fixedMatchingRatio w b)^2)/2 := by
    unfold secondSum
    rw [h₁]
    exact congrArg (fun x : ℝ => ((_ : ℝ)^2-x)/2) (extension_ratio_sum w N s (fun x => x^2))
  have fit (N) : MeanSupport.Fits (coarseFlag (extendMiddle N s)) (extendMiddle N s) := (fitting_iff_flag ..).mpr rfl
  unfold scalarCoarsePrice
  rw [extension_site_price w L s,extension_site_price w M s]
  simp only [scalarResidualCoefficient,commonMeanRate_eq_scalar _ _ _ (fit _),scalarGrossShape,selectedMeanShape,
    show ∀ N, firstSum (relativeMatching w (extendMiddle N s))=_ from h₁,
    show ∀ N, secondSum (relativeMatching w (extendMiddle N s))=_ from h₂,
    rawMeanPrice,extension_raw_fold,extension_raw_matching,extension_polar_matching,
    extension_pure,mask_of_flag,coarseSites_extend,matching_extend,fold_extend,card_map,OddFoldDegree,EvenFoldDegree]

/-- A fixed finite real number, involving only genuine physical middle
blocks, with the exact published conservative diagonal prices. -/
noncomputable def fixedPhysicalSeries (w : Target.Weil) :=
  ∑ s∈fixedMiddlePatterns,scalarCoarsePrice w (coarseFlag (extendMiddle 0 s)) (extendMiddle 0 s)

theorem physicalCoarseSeries_eq_fixed (w : Target.Weil) (L : ℕ) :
    physicalCoarseSeries w L=fixedPhysicalSeries w := by
  rw [physicalCoarseSeries,physical_coarse_mask_sum,scaleMiddlePatterns_sum,fixedPhysicalSeries]
  exact sum_congr rfl fun s _ => scalarCoarsePrice_extend w L 0 s

theorem physicalResidualPrice_eq_fixed (w : Target.Weil) (L : ℕ) :
    physicalResidualPrice (minimumComparisonRates w) L=fixedPhysicalSeries w :=
  (physicalResidualPrice_eq_coarse w L).trans (physicalCoarseSeries_eq_fixed w L)

/-- A single finite inequality gives the full asymptotic scalar completion. -/
theorem physicalScalarCompletion_of_fixed (w : Target.Weil) {free h : ℝ}
    (hnum : free+fixedPhysicalSeries w ≤ 64*h) : PhysicalScalarCompletion (minimumComparisonRates w) free h :=
  physicalScalarCompletion_of_price _ (Eventually.of_forall fun L => (physicalResidualPrice_eq_fixed w L).le) hnum

end Sarkozy.RecordInduction.Selected.Repair
