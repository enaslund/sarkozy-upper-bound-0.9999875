module

public import Supplement.PhysicalSelectedFiniteUpperEmbeddedParity
public import Supplement.PhysicalSelectedFiniteUpperRawSlots

/-! The price of the reference, generic, folded and matching factors for a
specified set of marked matching sites. Marking no matching site or one
matching site recovers the printed unframed rate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.BlockFrame Sarkozy.BlockAnchor Sarkozy.CancellationSteps Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.TheoremC Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper
  Sarkozy.RecordExpansion Sarkozy.Allocation ChosenMiddle
open Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
open Sarkozy.BracketEnergy Sarkozy.RecordExpansion.Choice

noncomputable def markedRate (w : Target.Weil) {L : ℕ} (σ : ScaleAtom L → MeanSupport.Coarse)
    (T : Finset (ScaleAtom L)) (a : ScaleAtom L) := if a∈T then (meanMatchingResources w L a).1 else rawMeanSite w σ a

theorem markedRate_empty (w : Target.Weil) {L : ℕ} (σ : ScaleAtom L → MeanSupport.Coarse) :
    (∏a,markedRate w σ ∅ a)=rawMeanPrice w σ := by
  simp only [markedRate,notMem_empty,ite_false,rawMeanSite_prod,rawMeanPrice]

theorem markedRate_matching (w : Target.Weil) {L : ℕ} (σ : ScaleAtom L → MeanSupport.Coarse)
    (hm : supportedInside σ (middleSites L)) (k : matchingMask σ) :
    (∏a,markedRate w σ {k.val} a)=rawMeanPrice w σ*relativeMatching w σ k := by
  have shape : σ k=.matching := (mem_filter.mp k.property).2
  obtain ⟨b,i,he,hi⟩ := middleSite_has_block (k : ScaleAtom L)
    (hm _ (shape ▸ (by decide : MeanSupport.Coarse.matching≠.inactive)))
  have hb : 0<(meanMatchingResources w L k).2 := by
    rw [he]
    change 0<(meanMatchingResources w L (.inl (.inr b))).2
    rw [meanMatchingResources,hi]
    exact (jointMatchingRatio hi (blockNonempty w b) ((root i).law _ (blockNonempty w b))).2.1
  let t := relativeMatching w σ k
  have local_rate (a : ScaleAtom L) : markedRate w σ {k.val} a=rawMeanSite w σ a*(if a=k.val then t else 1) := by
    by_cases h : a=k.val
    · subst a
      simp only [markedRate,mem_singleton,ite_true,rawMeanSite,shape,reduceCtorEq,ite_false,one_mul,t,relativeMatching]
      field_simp
    · simp only [markedRate,mem_singleton,ite_eq_right h,mul_one]
  simp_rw [local_rate]
  rw [prod_mul_distrib,rawMeanSite_prod]
  simp [t,rawMeanPrice]

/-- The empty matching marking is used when the upper changes and folded
sites already have even total skew. Otherwise one matching site is marked. -/
theorem unframedRate_markings (w : Target.Weil) {L : ℕ} (n : ℕ) (f : ScaleAtom L → Bool)
    (σ : ScaleAtom L → MeanSupport.Coarse) (hm : supportedInside σ (middleSites L)) :
    unframedRate w n f σ =
      if Even (n+MeanSupport.coarseCount f σ .fold) then ∏a,markedRate w σ ∅ a
      else ∑k : matchingMask σ,∏a,markedRate w σ {k.val} a := by
  unfold unframedRate
  split_ifs
  · rw [mul_one,markedRate_empty]
  · simp_rw [markedRate_matching w σ hm]
    rw [←mul_sum]
    rfl

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
