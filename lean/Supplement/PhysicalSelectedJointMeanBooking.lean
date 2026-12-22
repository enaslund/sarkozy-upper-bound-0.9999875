module

public import Supplement.PhysicalSelectedJointMeanClasses
public import Supplement.PhysicalSelectedJointMeanMatchingFibres
public import Supplement.PhysicalSelectedJointMeanPolarization

/-! Physical multisite mean credits from the four disjoint families of §24a.
Matching classes with a nonempty Q-set pay the product difference. Odd
and even folded classes pay the full product on the same coarse energy. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

namespace MeanSupport

theorem assigned_nonneg {J : Type} [Fintype J] [DecidableEq J] {X : J → Type} [∀ a,Fintype (X a)] [∀ a,DecidableEq (X a)]
    (μ : ∀ a,SlotMeasure (X a)) (p : ∀ a,MeanLetter → SlotMeasure (X a))
    (hμ : ∀ a,reservedCut.Positive (μ a)) (hp : ∀ a t,reservedCut.Positive (p a t))
    (f : J → Bool) (σ : J → Coarse) (F : (∀ a,X a) → ℝ) (c : Family) :
    0 ≤ assigned μ p f σ F c := by
  apply sum_nonneg
  intro τ _
  apply energy_nonneg_of_positive reservedCut
  intro a
  unfold letterAt
  split_ifs <;> first | exact hμ a | exact hp a _ | exact Variance.positive_zero _

end MeanSupport

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

def foldFamilyAdmissible {J : Type} [Fintype J] (f : J → Bool) (σ : J → MeanSupport.Coarse) (c : MeanSupport.Family) : Prop :=
  let k := MeanSupport.coarseCount f σ .fold
  (c=.odd ∧ (k=1 ∨ k=3 ∨ k=5) ∧ 1≤MeanSupport.coarseCount f σ .matching) ∨
    (c=.even ∧ (k=2 ∨ k=4 ∨ k=6))

/-- The lower mean charge for a fixed assignment. Its diagonal energy is
shared by every matching microstate in that assignment. -/
noncomputable def bookedMeanFibre (left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool)
    (σ : ScaleAtom L → MeanSupport.Coarse) (c : MeanSupport.Family) := open Classical in
  if MiddleSupport (activeMask f) ∧ MeanSupport.Fits f σ then
    if c=.matching ∧ MeanSupport.coarseCount f σ .fold=0 ∧ 2≤MeanSupport.coarseCount f σ .matching then
      (meanMatchingProduct hW L σ false-meanMatchingProduct hW L σ true)*meanCoarseEnergy U g H left L B σ
    else if foldFamilyAdmissible f σ c then meanMatchingProduct hW L σ false*meanCoarseEnergy U g H left L B σ
    else 0
  else 0

private theorem bookedMeanFibre_le (left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool)
    (σ : ScaleAtom L → MeanSupport.Coarse) (c : MeanSupport.Family) :
    bookedMeanFibre U g H left L B f σ c ≤ MeanSupport.assigned ((productionData H).R.law paperTail L)
      (selectedMeanLetter U g H true left L) f σ (Fₗ L B) c := by
  classical
  let μ := (productionData H).R.law paperTail L
  let p := selectedMeanLetter U g H true left L
  have hp := MeanSupport.assigned_nonneg μ p (fun a => (productionData H).law_positive (Or.inr (Or.inr rfl)) L a)
    (selectedMeanLetter_pos U g H true left L) f σ (Fₗ L B) c
  unfold bookedMeanFibre
  split_ifs with hm hq hfold
  · obtain ⟨rfl,hk,hn⟩ := hq
    rw [MeanSupport.matching_assigned _ _ _ _ hm.2 hk hn,physical_matching_fibre U g H left L B f hm.1 σ hm.2 false,
      physical_matching_fibre U g H left L B f hm.1 σ hm.2 true,sub_mul]
  · rw [MeanSupport.full_assigned _ _ _ _ hm.2 _ c hfold,physical_matching_fibre U g H left L B f hm.1 σ hm.2 false]
  · exact hp
  · exact hp

/-- Each section contributes its own restored α pairs, explicit matching
and fold fibres, and the untouched residual family at its true positive law. -/
noncomputable def bookedMeanFamily (left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool)
    (c : MeanSupport.Family) := match c with
  | .alpha => polarizedMeanPrice U g H left L B f
  | .residual => allocatedMeanFamily U g H left L B f .residual
  | .matching | .odd | .even => ∑ σ,bookedMeanFibre U g H left L B f σ c

theorem bookedMeanFamily_le (left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool) (c : MeanSupport.Family) :
    bookedMeanFamily U g H left L B f c ≤ allocatedMeanFamily U g H left L B f c := by
  classical
  have h (t : MeanSupport.Family) : (∑ σ,bookedMeanFibre U g H left L B f σ t)≤
      MeanSupport.amount ((productionData H).R.law paperTail L) (selectedMeanLetter U g H true left L) f (Fₗ L B) t :=
    (sum_le_sum fun σ _ => bookedMeanFibre_le U g H left L B f σ t).trans (MeanSupport.assigned_sum ..).le
  cases c with
  | alpha => exact polarizedMeanPrice_le U g H left L B f
  | residual => exact le_rfl
  | matching => exact h .matching
  | odd => exact h .odd
  | even => exact h .even

noncomputable def fourFamilyMultiCredit (left : Bool) (L : ℕ) (B : Finset ℤ) :=
  ∑ f∈multiSiteSupports (ScaleAtom L),∑ c,bookedMeanFamily U g H left L B f c

/-- All four prices apply simultaneously on the original physical tensor,
including the reference laws outside each nonempty support. -/
theorem fourFamilyMultiCredit_le (left : Bool) (L : ℕ) (B : Finset ℤ) :
    fourFamilyMultiCredit U g H left L B≤retainedMultiCredit H left L B :=
  (sum_le_sum fun f _ => sum_le_sum fun c _ => bookedMeanFamily_le U g H left L B f c).trans
    (physical_mean_families U g H left L B)

end Sarkozy.RecordInduction.Selected.Repair
