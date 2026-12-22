module

public import Supplement.PhysicalSelectedFiniteUpperPacketSum
public import Supplement.PhysicalSelectedJointFixedSeries
import all Supplement.PhysicalSelectedJointFixedSeries
import all Supplement.PhysicalSelectedJointScalarSupports
import all Supplement.PhysicalSelectedFiniteUpperParityCredit

/-! Collapse every allowed middle mask on a nonempty upper support to a
single pattern on the fixed middle blocks, including the empty pattern.
All coefficients and square-step weights are preserved at every scale. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Filter Finset Sarkozy.Allocation Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.FirstStagePaper Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.CancellationSteps Sarkozy.MainTarget
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.BlockFrame Sarkozy.PartVRecords Sarkozy.Functional
  Sarkozy.TheoremCBlock Sarkozy.BracketEnergy Sarkozy.MiddleRefinement Sarkozy.DensityChain2 Sarkozy.DensityChain
  Sarkozy.IndexSupport Sarkozy.FourierArithmetic Sarkozy.EnvelopeInputs Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordInduction.Production Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityFibre Sarkozy.Structured ChosenMiddle

set_option maxRecDepth 16384
set_option linter.constructorNameAsVariable false
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024

open Classical

private theorem physical_scope {L : ℕ} (f : ScaleAtom L → Bool) :
    f∈masks (middleSites L) ↔ MiddleSupport (activeMask f) := by
  simp only [masks,mem_filter,mem_univ,true_and]
  refine ⟨fun h => middle_mask h,?_⟩
  intro h a ha
  have member : a∈activeMask f := mem_filter.mpr ⟨mem_univ _,ha⟩
  obtain ⟨b,i,rfl,mid⟩ := h a member
  change blockEmbedding L b ∈ blockSites L \ sites L
  apply Finset.mem_sdiff.mpr
  refine ⟨mem_map.mpr ⟨b,mem_univ _,rfl⟩,?_⟩
  intro up
  obtain ⟨⟨j,b',hj⟩,_,eqn⟩ := mem_map.mp (show _∈univ.map (upperAtom L) from up)
  have beq : b'=b := Sum.inr.inj (Sum.inl.inj eqn)
  have band : blockSite b'=.inr j := (mem_filter.mp hj).2
  rw [beq,mid] at band
  cases band

noncomputable def allFixedMiddlePatterns :=
  univ.filter fun s : Blk → MeanSupport.Coarse => ∀ b∈coarseSites s,∃ i : Fin 33,blockSite b=.inl i

private noncomputable def tagged {J K : Type} [Fintype K] (S : Finset J) (tag : K → J) :=
  univ.filter (fun k => tag k∈S)

private theorem mask_sum {J K : Type} [Fintype J] [Fintype K] (S : Finset J) (Q : J → Finset K)
    (tag : K → J) (F : J → K → ℝ) (fit : ∀ j k,k∈Q j ↔ j=tag k) :
    (∑ j∈S,∑ k∈Q j,F j k)=∑ k∈tagged S tag,F (tag k) k := by
  have eq (j : J) : Q j=univ.filter (fun k => j=tag k) := by
    ext k
    simpa only [mem_filter,mem_univ,true_and] using fit j k
  simp_rw [eq]
  simp only [tagged,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_ite_eq']

private theorem tagged_scope (L : ℕ) (s : ScaleAtom L → MeanSupport.Coarse) :
    s∈tagged (masks (middleSites L)) coarseFlag ↔ MiddleSupport (coarseSites s) := by
  simp only [tagged,mem_filter,mem_univ,true_and,physical_scope,mask_of_flag]

private theorem extension_mem (L : ℕ) (s : Blk → MeanSupport.Coarse) :
    extendMiddle L s∈tagged (masks (middleSites L)) coarseFlag ↔ s∈allFixedMiddlePatterns := by
  rw [tagged_scope,extend_condition]
  simp only [allFixedMiddlePatterns,mem_filter,mem_univ,true_and]

private theorem recover (L : ℕ) : ∀ s∈tagged (masks (middleSites L)) coarseFlag,
    extendMiddle L (restrictMiddle s)=s := by
  intro s
  rw [tagged_scope]
  exact extend_restrict s

private theorem transport_sum {J K : Type} (S : Finset J) (T : Finset K) (e : J → K) (r : K → J)
    (accept : ∀ a,e a∈T ↔ a∈S) (left : ∀ a,r (e a)=a) (right : ∀ b∈T,e (r b)=b) (F : K → ℝ) :
    (∑ b∈T,F b)=∑ a∈S,F (e a) := by
  symm
  apply sum_bij (fun a _ => e a) (fun a ha => (accept a).mpr ha)
  · intro a _ b _ h
    simpa only [left] using congrArg r h
  · intro b hb
    exact ⟨r b,(accept _).mp ((right b hb).symm ▸ hb),right b hb⟩
  · intro _ _
    rfl

/-- Every admissible mask and pattern corresponds to exactly one fixed
block pattern. The class restriction for a nonempty upper support allows
middle degree zero and one as well as every higher degree. -/
theorem sum_on_fixed_patterns (L : ℕ) (F : (ScaleAtom L → Bool) → (ScaleAtom L → MeanSupport.Coarse) → ℝ) :
    (∑ f∈masks (middleSites L),∑ σ∈compatibleMeanChoices f,F f σ)=
      ∑ s∈allFixedMiddlePatterns,F (coarseFlag (extendMiddle L s)) (extendMiddle L s) := by
  have fits (f : ScaleAtom L → Bool) (s : ScaleAtom L → MeanSupport.Coarse) : s∈compatibleMeanChoices f ↔ f=coarseFlag s := by
    simp only [compatibleMeanChoices,mem_filter,mem_univ,true_and,fitting_iff_flag]
  apply (mask_sum (masks (middleSites L)) compatibleMeanChoices coarseFlag F fits).trans
  exact transport_sum allFixedMiddlePatterns (tagged (masks (middleSites L)) coarseFlag)
    (extendMiddle L) restrictMiddle (extension_mem L) (fun _ => rfl) (recover L)
    (fun s => F (coarseFlag s) s)

theorem middlePacketPrice_extend (w : Target.Weil) (L M n : ℕ) (s : Blk → MeanSupport.Coarse) :
    middlePacketPrice w n (coarseFlag (extendMiddle L s)) (extendMiddle L s)=
      middlePacketPrice w n (coarseFlag (extendMiddle M s)) (extendMiddle M s) := by
  have fit (N) : MeanSupport.Fits (coarseFlag (extendMiddle N s)) (extendMiddle N s) := (fitting_iff_flag ..).mpr rfl
  have generic (N) : genericSites (extendMiddle N s)=(genericSites s).map (blockInjection N) :=
    colourSites_extend N s (fun c => c=.generic) (by decide)
  have ratios (N) : firstSum (relativeMatching w (extendMiddle N s))=∑ b∈matchingMask s,fixedMatchingRatio w b :=
    extension_ratio_sum w N s id
  have folds (N) : (∏ a,meanFoldFactor w (extendMiddle N s) a)=
      ∏ b : Blk,meanFoldFactor w (extendMiddle 0 s) (blockInjection 0 b) :=
    block_product _ (fun _ => rfl) (fun _ => rfl)
  simp only [middlePacketPrice,extension_site_price,parityRate,unframedRate,rawMeanPrice,parityCoefficient,
    folds,ratios,coarseCount_fold _ _ (fit _),generic_count,generic,matching_extend,fold_extend,card_map,
    extension_raw_matching,extension_raw_fold]

/-- A single finite scalar, independent of the induction scale, prices
the middle patterns of each upper parity. -/
noncomputable def fixedUpperParityPrice (w : Target.Weil) (n : ℕ) :=
  ∑ s∈allFixedMiddlePatterns,middlePacketPrice w n (coarseFlag (extendMiddle 0 s)) (extendMiddle 0 s)

theorem middlePacketSum_eq_fixed (w : Target.Weil) (n L : ℕ) :
    (∑ f∈masks (middleSites L),∑ σ∈compatibleMeanChoices f,middlePacketPrice w n f σ)=fixedUpperParityPrice w n := by
  rw [sum_on_fixed_patterns,fixedUpperParityPrice]
  exact sum_congr rfl fun s _ => middlePacketPrice_extend w L 0 n s

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
