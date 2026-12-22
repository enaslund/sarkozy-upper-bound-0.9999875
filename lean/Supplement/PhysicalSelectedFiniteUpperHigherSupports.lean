module

public import Supplement.PhysicalSelectedFiniteUpperHigherMonomial
import all Supplement.PhysicalSelectedJointRepeatedBlocks
/-! Count the four disjoint kinds of middle site and the independent upper
orientation of a raw higher word. Relaxing disjointness only adds positive terms. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.MainTarget Sarkozy.RecordExpansion
  Sarkozy.RecordExpansion.Choice Sarkozy.TheoremCBlock Sarkozy.BracketEnergy Sarkozy.DensityChain2
  Sarkozy.DensityChain Sarkozy.PaperFrame Sarkozy.IndexSupport Sarkozy.EnvelopeInputs
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.EnvelopeEnergiesPaper ChosenMiddle
open Classical
variable {J : Type} [Fintype J] [DecidableEq J]
set_option maxRecDepth 8192

abbrev HigherWord (J : Type) := (J → MeanSupport.Coarse) × (J → Option ChangeType)
abbrev HigherSlots (J : Type) := (Finset J × Finset J × Finset J × Finset J) × (J → Option ChangeType)

noncomputable def asSlots (u : Finset J) (z : HigherWord J) : HigherSlots J :=
  let T := matchingPart z.2 z.1
  ((foldMask z.1,T,matchingMask z.1 \ T,genericMask z.1),upperPart u z.2)

noncomputable def higherWords (u m : Finset J) : Finset (HigherWord J) :=
  univ.filter fun z => validRawShape u m z.2 z.1 ∧ 2≤(matchingPart z.2 z.1).card ∧
    ¬Disjoint (markedSites z.2) u ∧ Even (skewSites z.2).card

noncomputable def higherSlots (u m : Finset J) : Finset (HigherSlots J) :=
  ((m.powerset ×ˢ (m.powerset.filter (fun T => 2≤T.card) ×ˢ (m.powerset ×ˢ m.powerset))) ×ˢ
      (orientationsOn u (fun _ => True))).filter
    fun t => Even ((skewSites t.2).card+t.1.1.card+t.1.2.1.card)

private theorem matching_subset (z : HigherWord J) : matchingPart z.2 z.1 ⊆ matchingMask z.1 := inter_subset_left

theorem higher_encoding (u m : Finset J) (dis : Disjoint u m) :
    Set.InjOn (asSlots u) (↑(higherWords u m)) ∧
    ∀ z∈higherWords u m,asSlots u z∈higherSlots u m := by
  constructor
  · intro z hz w hw eq
    have E (z : HigherWord J) :
        (asSlots u z).1.2.2.1 ∪ (asSlots u z).1.2.1 = matchingMask z.1 :=
      sdiff_union_of_subset (matching_subset z)
    have ueq : upperPart u z.2=upperPart u w.2 := congrArg Prod.snd eq
    have teq : matchingPart z.2 z.1=matchingPart w.2 w.1 := congrArg (fun t : HigherSlots J => t.1.2.1) eq
    have meq : matchingMask z.1=matchingMask w.1 :=
      (E z).symm.trans ((congrArg (fun t : HigherSlots J => t.1.2.2.1 ∪ t.1.2.1) eq).trans (E w))
    have feq : foldMask z.1=foldMask w.1 := congrArg (fun t : HigherSlots J => t.1.1) eq
    have geq : genericMask z.1=genericMask w.1 := congrArg (fun t : HigherSlots J => t.1.2.2.2) eq
    have zeq : z.1=w.1 := masks_injective (Prod.ext feq (Prod.ext meq geq))
    apply Prod.ext zeq
    calc
      _ = insertMiddle (upperPart u z.2) z.1 (matchingPart z.2 z.1) :=
        (valid_recover dis (mem_filter.mp hz).2.1).symm
      _ = insertMiddle (upperPart u w.2) w.1 (matchingPart w.2 w.1) := by rw [ueq,teq,zeq]
      _ = _ := valid_recover dis (mem_filter.mp hw).2.1
  · intro z hz
    obtain ⟨valid,card,touch,even⟩ := (mem_filter.mp hz).2
    have supported := valid_supported valid
    have F : foldMask z.1 ⊆ m := fun a ha => supported a ((mem_filter.mp ha).2 ▸ (by decide : MeanSupport.Coarse.fold ≠ .inactive))
    have V : matchingMask z.1 ⊆ m := fun a ha => supported a ((mem_filter.mp ha).2 ▸ (by decide : MeanSupport.Coarse.matching ≠ .inactive))
    have G : genericMask z.1 ⊆ m := fun a ha => supported a ((mem_filter.mp ha).2 ▸ (by decide : MeanSupport.Coarse.generic ≠ .inactive))
    have T := matching_subset z
    have parity := inserted_skew_card u m dis _ (upperPart_subset u z.2) _ supported _ T
    rw [valid_recover dis valid] at parity
    simp only [higherSlots,asSlots,mem_filter,mem_product,mem_powerset,mem_orientationsOn]
    exact ⟨⟨⟨F,⟨T.trans V,card⟩,sdiff_subset.trans V,G⟩,upperPart_nonempty touch,upperPart_subset u z.2,trivial⟩,parity ▸ even⟩

noncomputable def slotCost (x v g : J → ℝ) (P : (J → Option ChangeType) → ℝ) (t : HigherSlots J) :=
  (∏ a∈t.1.1,x a)*(∏a∈t.1.2.1,x a)*(∏a∈t.1.2.2.1,v a)*(∏a∈t.1.2.2.2,g a)*P t.2

omit [Fintype J] [DecidableEq J] in
theorem slotCost_nonneg (x v g : J → ℝ) (P : (J → Option ChangeType) → ℝ)
    (hx : ∀a,0≤x a) (hv : ∀a,0≤v a) (hg : ∀a,0≤g a) (hP : ∀u,0≤P u) (t : HigherSlots J) :
    0 ≤ slotCost x v g P t :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (prod_nonneg fun a _ => hx a) (prod_nonneg fun a _ => hx a))
    (prod_nonneg fun a _ => hv a)) (prod_nonneg fun a _ => hg a)) (hP _)

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
