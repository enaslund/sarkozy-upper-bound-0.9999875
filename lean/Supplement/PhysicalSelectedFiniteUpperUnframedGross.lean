module

public import Supplement.PhysicalSelectedFiniteUpperGrossFibres
public import Supplement.PhysicalSelectedFiniteUpperMarkingInjection
public import Supplement.PhysicalSelectedFiniteUpperRawChanges

/-! Recover the paper's complete gross unframed family inside the raw
comparison envelope, including the unique matching mark on opposite parity. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.BlockFrame Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.MainTarget
  Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion
  Sarkozy.RecordInduction.Production Sarkozy.Variance Sarkozy.FirstStagePaper Sarkozy.MiddleRefinement
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.TheoremCBlock ChosenMiddle
open Classical

set_option synthInstance.maxSize 1024
set_option maxRecDepth 16384
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1200000

noncomputable def shapeSupport {J : Type} (σ : J → MeanSupport.Coarse) : J → Bool :=
  fun a => decide (σ a≠.inactive)

theorem fits_shapeSupport {J : Type} (σ : J → MeanSupport.Coarse) : MeanSupport.Fits (shapeSupport σ) σ := by
  intro a
  simp [shapeSupport]

theorem shapeSupport_unique {J : Type} {σ : J → MeanSupport.Coarse} {f : J → Bool} (h : MeanSupport.Fits f σ) :
    shapeSupport σ=f := by
  funext a
  cases he : f a with
  | false => simp [shapeSupport,(h a).mpr he]
  | true => have p : σ a≠.inactive := fun hh => Bool.noConfusion (he.symm.trans ((h a).mp hh));simp [shapeSupport,p]

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

local notation "D" => productionData H
local notation "AtomLaw" => TheoremCBlock.AtomMeasure paperM0 (paperAtomMap blockMap) paperTail
local notation "Fₗ" => blockLift paperM0 (paperAtomMap blockMap) paperTail

noncomputable def unframedGrossAt (left : Bool) (L : ℕ) (B : Finset ℤ) (u : ScaleAtom L → Option ChangeType)
    (σ : ScaleAtom L → MeanSupport.Coarse) :=
  unframedRate hW (skewSites u).card (shapeSupport σ) σ*
    ∑j∈univ.filter (MeanOrientationFits σ),packetEnergy U g H left L B u σ j

noncomputable def unframedGross (left : Bool) (L : ℕ) (B : Finset ℤ) :=
  ∑σ∈univ.filter (fun σ : ScaleAtom L → MeanSupport.Coarse => supportedInside σ (middleSites L)),
    ∑u∈upperOnly (sites L),unframedGrossAt U g H left L B u σ

theorem unframedGrossAt_markings (left : Bool) (L : ℕ) (B : Finset ℤ) (u : ScaleAtom L → Option ChangeType)
    (hu : markedSites u⊆sites L) (σ : ScaleAtom L → MeanSupport.Coarse) (hm : supportedInside σ (middleSites L)) :
    unframedGrossAt U g H left L B u σ=
      ∑m:Option ↥(matchingMask σ),if allowedMark u σ m then
        rawShapeEnergy U g H left L B (insertMiddle u σ (matchingMark σ m)) σ else 0 := by
  let E := ∑j∈univ.filter (MeanOrientationFits σ),packetEnergy U g H left L B u σ j
  have card := coarseCount_fold (shapeSupport σ) σ (fits_shapeSupport σ)
  rw [unframedGrossAt,unframedRate_markings hW _ _ σ hm,card,Fintype.sum_option]
  by_cases h : Even ((skewSites u).card+(foldMask σ).card)
  · simp only [allowedMark,ite_eq_left h,reduceCtorEq,ite_false,sum_const_zero,ite_true,matchingMark,add_zero]
    symm
    exact inserted_shape_energy U g H left L B u hu σ hm ∅ (empty_subset _)
  · simp only [allowedMark,ite_eq_right h,Option.isSome_none,Bool.false_eq_true,ite_false,Option.isSome_some,ite_true,zero_add,matchingMark]
    rw [sum_mul]
    apply sum_congr rfl
    intro k _
    exact (inserted_shape_energy U g H left L B u hu σ hm {k.val} (singleton_subset_iff.mpr k.property)).symm

private theorem marks_sum_as_pairs {J : Type} [Fintype J] [DecidableEq J] (U : Finset J)
    (σ : J → MeanSupport.Coarse) (z : (J → Option ChangeType) → ℝ) :
    (∑u∈upperOnly U,∑m:Option ↥(matchingMask σ),if allowedMark u σ m then z (insertMiddle u σ (matchingMark σ m)) else 0)=
    ∑x∈upperMarkings U σ,z (insertMiddle x.1 σ (matchingMark σ x.2)) := by
  classical
  unfold upperMarkings
  rw [sum_filter,sum_product]

private theorem upperOnly_subset {J : Type} [Fintype J] [DecidableEq J] (U : Finset J) {u : J → Option ChangeType}
    (h : u∈upperOnly U) : markedSites u⊆U := (mem_filter.mp h).2.2

private theorem sum_shapes {J : Type} [Fintype J] [DecidableEq J] (U M : Finset J) (dis : Disjoint U M)
    (E : (J → Option ChangeType) → (J → MeanSupport.Coarse) → ℝ)
    (Z : (J → Option ChangeType) → (J → MeanSupport.Coarse) → ℝ)
    (hz : ∀ κ σ, 0 ≤ Z κ σ)
    (expansion : ∀ u,markedSites u⊆U → ∀ σ,supportedInside σ M →
      E u σ=∑m:Option ↥(matchingMask σ),if allowedMark u σ m then Z (insertMiddle u σ (matchingMark σ m)) σ else 0) :
    (∑σ∈univ.filter (fun s => supportedInside s M),∑u∈upperOnly U,E u σ) ≤
      ∑κ∈touchingEven U,∑σ,Z κ σ := by
  classical
  rw [sum_comm (s:=touchingEven U)]
  refine (sum_le_sum fun σ hσ => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun σ _ _ => sum_nonneg fun κ _ => hz κ σ))
  have hm : supportedInside σ M := (mem_filter.mp hσ).2
  rw [sum_congr rfl (fun u hu => expansion u (upperOnly_subset U hu) σ hm),
    marks_sum_as_pairs U σ (fun κ => Z κ σ)]
  exact marked_sum_le U M dis σ hm _ (fun κ => hz κ σ)

theorem unframedGross_le_raw (left : Bool) (L : ℕ) (B : Finset ℤ) :
    unframedGross U g H left L B ≤ rawCost H L B ((D).GB.N₀ L) := by
  have dis : Disjoint (sites L) (middleSites L) := disjoint_left.mpr fun a u m =>
    (mem_sdiff.mp (show a∈blockSites L \ sites L by simpa only [middleSites] using m)).2 u
  rw [rawCost_shapes U g H left L B]
  exact sum_shapes (sites L) (middleSites L) dis (unframedGrossAt U g H left L B)
    (rawShapeEnergy U g H left L B) (rawShapeEnergy_nonneg U g H left L B) (unframedGrossAt_markings U g H left L B)

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
