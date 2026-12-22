module

public import Supplement.PhysicalSelectedFiniteUpperUnframedGross
import all Supplement.PhysicalSelectedFiniteUpperUnframedGross
import all Supplement.PhysicalSelectedFiniteUpperMarkingInjection

/-! The orientations left over after taking the even, unmarked or odd,
single-matching-armed middle family, with their original diagonal laws. -/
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


noncomputable def creditedOrientations {J : Type} [Fintype J] [DecidableEq J]
    (U M : Finset J) (σ : J → MeanSupport.Coarse) : Finset (J → Option ChangeType) :=
  if supportedInside σ M then
    (upperMarkings U σ).image (fun x => insertMiddle x.1 σ (matchingMark σ x.2))
  else ∅

private theorem credited_sub {J : Type} [Fintype J] [DecidableEq J] (U M : Finset J) (dis : Disjoint U M)
    (σ : J → MeanSupport.Coarse) : creditedOrientations U M σ ⊆ touchingEven U := by
  unfold creditedOrientations
  split_ifs with hm
  · intro κ hκ
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hκ
    exact inserted_even U M dis σ hm hx
  · exact empty_subset _

private theorem partition_shapes {J : Type} [Fintype J] [DecidableEq J] (U M : Finset J) (dis : Disjoint U M)
    (E Z : (J → Option ChangeType) → (J → MeanSupport.Coarse) → ℝ)
    (expansion : ∀u,markedSites u⊆U → ∀σ,supportedInside σ M →
        E u σ=∑m:Option ↥(matchingMask σ),if allowedMark u σ m then Z (insertMiddle u σ (matchingMark σ m)) σ else 0) :
    (∑κ∈touchingEven U,∑σ,Z κ σ)=
      (∑σ∈univ.filter (fun s => supportedInside s M),∑u∈upperOnly U,E u σ)+
      ∑σ,∑κ∈touchingEven U \ creditedOrientations U M σ,Z κ σ := by
  classical
  rw [sum_filter,←sum_add_distrib,sum_comm (s:=touchingEven U)]
  apply sum_congr rfl
  intro σ _
  rw [←sum_sdiff (f:=fun κ => Z κ σ) (credited_sub U M dis σ),add_comm (∑ κ∈_ \ _,_)]
  apply congrArg (· + _)
  by_cases hm : supportedInside σ M
  · rw [ite_eq_left hm,creditedOrientations,ite_eq_left hm,sum_image (inserted_inj U M dis σ hm)]
    rw [sum_congr rfl (fun u hu => expansion u (upperOnly_subset U hu) σ hm),
      marks_sum_as_pairs U σ (fun κ => Z κ σ)]
  · simp only [creditedOrientations,hm,ite_false,sum_empty]

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

local notation "D" => productionData H
local notation "AtomLaw" => TheoremCBlock.AtomMeasure paperM0 (paperAtomMap blockMap) paperTail
local notation "Fₗ" => blockLift paperM0 (paperAtomMap blockMap) paperTail


noncomputable def uncreditedRawCost (left : Bool) (L : ℕ) (B : Finset ℤ) :=
  ∑σ : ScaleAtom L → MeanSupport.Coarse,∑κ∈touchingEven (sites L) \ creditedOrientations (sites L) (middleSites L) σ,
    rawShapeEnergy U g H left L B κ σ

theorem uncreditedRawCost_nonneg (left : Bool) (L : ℕ) (B : Finset ℤ) :
    0 ≤ uncreditedRawCost U g H left L B :=
  sum_nonneg fun σ _ => sum_nonneg fun κ _ => rawShapeEnergy_nonneg U g H left L B κ σ

theorem rawCost_partition (left : Bool) (L : ℕ) (B : Finset ℤ) :
    rawCost H L B ((D).GB.N₀ L) = unframedGross U g H left L B+uncreditedRawCost U g H left L B := by
  have dis : Disjoint (sites L) (middleSites L) := disjoint_left.mpr fun a u m =>
    (mem_sdiff.mp (show a∈blockSites L \ sites L by simpa only [middleSites] using m)).2 u
  rw [rawCost_shapes U g H left L B]
  exact partition_shapes (sites L) (middleSites L) dis (unframedGrossAt U g H left L B)
    (rawShapeEnergy U g H left L B) (unframedGrossAt_markings U g H left L B)

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
