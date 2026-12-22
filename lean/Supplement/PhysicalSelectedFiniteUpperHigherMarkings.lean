module

public import Supplement.PhysicalSelectedFiniteUpperGrossRemainder
import all Supplement.PhysicalSelectedFiniteUpperEmbeddedParity

/-! The other nonzero raw orientations are exactly the higher matching
markings on the same shape, with their actual upper sign choices. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
open Finset Sarkozy.TheoremC Sarkozy.RecordExpansion
open Classical
set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 220000

def validMiddleSlot : Option ChangeType → MeanSupport.Coarse → Prop
  | none,.inactive | none,.generic | none,.matching | some .skew,.matching | some .skew,.fold => True
  | _,_ => False

variable {J : Type} [Fintype J] [DecidableEq J]

def validRawShape (U M : Finset J) (κ : J → Option ChangeType) (σ : J → MeanSupport.Coarse) : Prop :=
  ∀a,if a∈M then validMiddleSlot (κ a) (σ a) else σ a=.inactive ∧ (a∉U → κ a=none)

noncomputable def upperPart (U : Finset J) (κ : J → Option ChangeType) (a : J) :=
  if a∈U then κ a else none

noncomputable def matchingPart (κ : J → Option ChangeType) (σ : J → MeanSupport.Coarse) :=
  matchingMask σ ∩ skewSites κ

omit [Fintype J] in
theorem valid_supported {U M : Finset J} {κ : J → Option ChangeType} {σ : J → MeanSupport.Coarse}
    (h : validRawShape U M κ σ) : supportedInside σ M := by
  intro a non
  by_contra off
  exact non ((ite_eq_right off ▸ h a).1)

theorem upperPart_subset (U : Finset J) (κ : J → Option ChangeType) : markedSites (upperPart U κ)⊆U := by
  intro a ha
  by_contra off
  have m := (mem_filter.mp ha).2
  simp only [upperPart,ite_eq_right off,Option.isSome_none,Bool.false_eq_true] at m

theorem upperPart_nonempty {U : Finset J} {κ : J → Option ChangeType} (h : ¬Disjoint (markedSites κ) U) :
    (markedSites (upperPart U κ)).Nonempty := by
  obtain ⟨a,ha,hs⟩ := not_disjoint_iff.mp h
  exact ⟨a,mem_filter.mpr ⟨mem_univ _,by simpa only [upperPart,ite_eq_left hs] using (mem_filter.mp ha).2⟩⟩

theorem valid_recover {U M : Finset J} (dis : Disjoint U M) {κ : J → Option ChangeType} {σ : J → MeanSupport.Coarse}
    (h : validRawShape U M κ σ) :
    insertMiddle (upperPart U κ) σ (matchingPart κ σ)=κ := by
  funext a
  by_cases mid : a∈M
  · have un : a∉U := fun up => disjoint_left.mp dis up mid
    have hv : validMiddleSlot (κ a) (σ a) := by simpa only [ite_eq_left mid] using h a
    simp only [insertMiddle,upperPart,ite_eq_right un,matchingPart,mem_union,mem_inter,foldMask,matchingMask,skewSites,
      mem_filter,mem_univ,true_and]
    cases ek : κ a with
    | none => cases es : σ a <;> simp only [ek,es,validMiddleSlot] at hv <;> simp
    | some e => cases e <;> cases es : σ a <;> simp only [ek,es,validMiddleSlot] at hv <;> simp
  · have hv : σ a=.inactive ∧ (a∉U → κ a=none) := by simpa only [ite_eq_right mid] using h a
    simp only [insertMiddle,upperPart,matchingPart,mem_union,mem_inter,foldMask,matchingMask,skewSites,
      mem_filter,mem_univ,true_and,hv.1,reduceCtorEq,false_and,or_self,ite_false]
    split_ifs with hU
    · rfl
    · exact (hv.2 hU).symm

theorem credited_of_small {U M : Finset J} (dis : Disjoint U M) {κ : J → Option ChangeType} {σ : J → MeanSupport.Coarse}
    (valid : validRawShape U M κ σ) (par : κ∈touchingEven U) (small : (matchingPart κ σ).card ≤ 1) :
    κ∈creditedOrientations U M σ := by
  let u := upperPart U κ
  let T := matchingPart κ σ
  have sel := (mem_filter.mp par).2
  have hs := valid_supported valid
  have hu : markedSites u⊆U := upperPart_subset U κ
  have hn : u∈upperOnly U := mem_filter.mpr ⟨mem_univ _,upperPart_nonempty sel.1,hu⟩
  have sub : T⊆matchingMask σ := inter_subset_left
  have id : insertMiddle u σ T=κ := valid_recover dis valid
  have all : Even ((skewSites u).card+(foldMask σ).card+T.card) := by
    rw [←inserted_skew_card U M dis u hu σ hs T sub,id]
    exact sel.2
  rw [creditedOrientations,ite_eq_left hs]
  by_cases empty : T=∅
  · have ev : Even ((skewSites u).card+(foldMask σ).card) := by simpa only [empty,card_empty,add_zero] using all
    refine mem_image.mpr ⟨(u,none),mem_filter.mpr ⟨mem_product.mpr ⟨hn,mem_univ _⟩,?_⟩,?_⟩
    · simp only [allowedMark,ite_eq_left ev]
    · simpa only [matchingMark,empty] using id
  · change T.card≤1 at small
    have card : T.card=1 := by have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty);omega
    obtain ⟨a,one⟩ := card_eq_one.mp card
    have am : a∈matchingMask σ := sub (one ▸ mem_singleton_self a)
    have ne : ¬Even ((skewSites u).card+(foldMask σ).card) := by
      rw [card] at all
      intro ev
      obtain ⟨m,hm⟩ := ev
      obtain ⟨k,hk⟩ := all
      omega
    let m : Option ↥(matchingMask σ) := some ⟨a,am⟩
    refine mem_image.mpr ⟨(u,m),mem_filter.mpr ⟨mem_product.mpr ⟨hn,mem_univ _⟩,?_⟩,?_⟩
    · simp only [allowedMark,ite_eq_right ne,m,Option.isSome_some]
    · simpa only [m,matchingMark,one] using id

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
