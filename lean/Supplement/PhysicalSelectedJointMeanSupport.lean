module

public import Supplement.PhysicalSelectedJointMeanExpansion

/-! The four disjoint multisite allocations on the actual chosen refinement,
with its original non-middle records and reference outside each support. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.MiddleRefinement ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

def atOther {X : Type} [Fintype X] (k : SlotMeasure X) (r : MeanLetter) := if r=.other then k else 0

/-- With `allocated` true the two side letters use their proven α and σα
diagonal bounds. The five letters otherwise give the original increment. -/
noncomputable def selectedMeanLetter (allocated left : Bool) (L : ℕ) :
    (a : ScaleAtom L) → MeanLetter → TheoremCBlock.AtomMeasure paperM0 blocks paperTail L a
  | .inl (.inr b) => match blockSite b with
    | .inl i => if allocated then allocatedMeanLetter hW b i else actualMeanLetter hW b i
    | .inr _ => atOther (retainedSiteIncrement H left L (.inl (.inr b)))
  | .inl (.inl q) => atOther (retainedSiteIncrement H left L (.inl (.inl q)))
  | .inr j => atOther (retainedSiteIncrement H left L (.inr j))

private theorem atOther_sum {X : Type} [Fintype X] (k : SlotMeasure X) : ∑ t,atOther k t=k := by
  simp [atOther]

private theorem full_increment_pos (L : ℕ) (left : Bool) (a : ScaleAtom L) : reservedCut.Positive (retainedSiteIncrement H left L a) := by
  unfold retainedSiteIncrement
  rw [(productionData H).GB.N₀_sub]
  have hh := ReflectionCut.Positive.sum univ fun j _ => EnvelopesPaper.positive_of_nonneg_diagonal
    ((productionData H).GB.κu_pos L a j).1 ((productionData H).GB.κu_diag L a j)
  exact hh.add (retainedMean_facts H left L a).2.1

/-- No letter is lost or duplicated in the expansion at an actual atom. -/
theorem selectedMeanLetter_sum (left : Bool) (L : ℕ) (a : ScaleAtom L) :
    (∑ r,selectedMeanLetter U g H false left L a r)=retainedSiteIncrement H left L a := by
  rcases a with (q|b)|j
  · exact atOther_sum _
  · cases hs : blockSite b with
    | inr t => simpa only [selectedMeanLetter,hs] using atOther_sum (retainedSiteIncrement H left L (.inl (.inr b)))
    | inl i =>
      simp only [selectedMeanLetter,hs,Bool.false_eq_true,ite_false]
      rw [retainedSiteIncrement_middle U g H left L b i hs,sum_meanLetter]
      simp only [actualMeanLetter,oneBlockIncrement,Fintype.sum_sum_type,smul_add,add_zero]
      abel
  · exact atOther_sum _

theorem selectedMeanLetter_pos (allocated left : Bool) (L : ℕ) (a : ScaleAtom L) (r : MeanLetter) :
    reservedCut.Positive (selectedMeanLetter U g H allocated left L a r) := by
  have other (a : ScaleAtom L) : reservedCut.Positive (atOther (retainedSiteIncrement H left L a) r) := by
    unfold atOther
    split_ifs <;> first | exact full_increment_pos U g H L left a | exact Variance.positive_zero _
  rcases a with (q|b)|j
  · exact other _
  · cases hs : blockSite b with
    | inr t => exact (show _ from by simpa only [selectedMeanLetter,hs] using other (.inl (.inr b)))
    | inl i => cases allocated <;> first
        | simpa only [selectedMeanLetter,hs,Bool.false_eq_true,ite_false] using actualMeanLetter_positive hW hs r
        | simpa only [selectedMeanLetter,hs,ite_true] using allocatedMeanLetter_positive hW hs r
  · exact other _

theorem selectedMeanLetter_order (left : Bool) (L : ℕ) (a : ScaleAtom L) (r : MeanLetter) :
    reservedCut.Below (selectedMeanLetter U g H true left L a r) (selectedMeanLetter U g H false left L a r) := by
  rcases a with (q|b)|j
  · exact below_refl _ _
  · cases hs : blockSite b with
    | inl i => simpa only [selectedMeanLetter,hs,Bool.false_eq_true,ite_false,ite_true] using allocatedMeanLetter_below hW hs r
    | inr i => simp only [selectedMeanLetter,hs];exact below_refl _ _
  · exact below_refl _ _

/-- Family energies on the actual support and its original outside frame.
Unallocated words remain available at full price in the residual family. -/
noncomputable def allocatedMeanFamily (left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool) (c : MeanSupport.Family) :=
  MeanSupport.amount ((productionData H).R.law paperTail L) (selectedMeanLetter U g H (c≠.residual) left L) f (Fₗ L B) c

/-- An actual simultaneous lower bound on the mean, before scalar booking.
It spends each positive multisite word in its own family exactly once. -/
theorem physical_mean_families (left : Bool) (L : ℕ) (B : Finset ℤ) :
    (∑ f∈multiSiteSupports (ScaleAtom L),∑ c,allocatedMeanFamily U g H left L B f c)≤retainedMultiCredit H left L B := by
  classical
  apply sum_le_sum
  intro f _
  let μ := (productionData H).R.law paperTail L
  let p := selectedMeanLetter U g H true left L
  let q := selectedMeanLetter U g H false left L
  have eq := MeanSupport.amounts μ (retainedSiteIncrement H left L) q (selectedMeanLetter_sum U g H left L) f (Fₗ L B)
  apply le_trans _ eq.le
  apply sum_le_sum
  intro c _
  cases hc : decide (c≠MeanSupport.Family.residual) with
  | false => exact (show _ from by simp only [allocatedMeanFamily,hc];exact le_rfl)
  | true =>
    have hm := MeanSupport.amount_mono μ p q (fun a => (productionData H).law_positive (Or.inr (Or.inr rfl)) L a)
      (selectedMeanLetter_pos U g H true left L) (selectedMeanLetter_order U g H left L) f (Fₗ L B) c
    simpa only [allocatedMeanFamily,hc] using hm

end Sarkozy.RecordInduction.Selected.Repair
