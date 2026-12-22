module

public import Supplement.PhysicalSelectedFiniteUpperOrientations

/-! Place the raw middle skew sites in a specified upper orientation. The two
images are disjoint, and the marked matching positions can be recovered from
the resulting full orientation and the middle pattern. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.RecordExpansion Sarkozy.ClassData Sarkozy.TheoremC
open Classical

set_option maxRecDepth 8192

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Fill the undefined middle skew positions in a purely-upper word. -/
noncomputable def insertMiddle (u : J → Option ChangeType) (σ : J → MeanSupport.Coarse) (T : Finset J) :
    J → Option ChangeType := fun a => if a∈foldMask σ ∪ T then some .skew else u a

def supportedInside (σ : J → MeanSupport.Coarse) (s : Finset J) := ∀ a,σ a≠.inactive → a∈s

theorem split_skews (u : J → Option ChangeType) (σ : J → MeanSupport.Coarse) (T : Finset J) :
    skewSites (insertMiddle u σ T)=skewSites u ∪ (foldMask σ ∪ T) := by
  ext a
  change (a∈univ.filter (fun b => insertMiddle u σ T b=some .skew)) ↔ _
  rw [mem_union]
  simp only [skewSites,mem_filter,mem_univ,true_and]
  change (if a∈foldMask σ∪T then some ChangeType.skew else u a)=some .skew ↔ _
  by_cases h : a∈foldMask σ∪T
  · rw [ite_eq_left h];exact iff_of_true rfl (Or.inr h)
  · rw [ite_eq_right h];exact (or_iff_left h).symm

omit [DecidableEq J] in
private theorem disjoint_fold_match (σ : J → MeanSupport.Coarse) : Disjoint (foldMask σ) (matchingMask σ) :=
  disjoint_left.mpr fun _ hf hm => MeanSupport.Coarse.noConfusion ((mem_filter.mp hf).2.symm.trans (mem_filter.mp hm).2)

private theorem member_middle {M : Finset J} {σ : J → MeanSupport.Coarse} (hσ : supportedInside σ M)
    {T : Finset J} (ht : T⊆matchingMask σ) : foldMask σ∪T ⊆ M := by
  intro a ha
  rcases mem_union.mp ha with h|h
  · exact hσ a ((mem_filter.mp h).2 ▸ (by decide : MeanSupport.Coarse.fold≠.inactive))
  · exact hσ a ((mem_filter.mp (ht h)).2 ▸ (by decide : MeanSupport.Coarse.matching≠.inactive))

theorem inserted_skew_card (U M : Finset J) (dis : Disjoint U M)
    (u : J → Option ChangeType) (hu : markedSites u ⊆ U)
    (σ : J → MeanSupport.Coarse) (hσ : supportedInside σ M) (T : Finset J) (ht : T⊆matchingMask σ) :
    (skewSites (insertMiddle u σ T)).card=(skewSites u).card+(foldMask σ).card+T.card := by
  have hs : skewSites u ⊆ U := fun a ha => hu (mem_filter.mpr ⟨mem_univ _,by simp only [(mem_filter.mp ha).2,Option.isSome_some]⟩)
  rw [split_skews,card_union_of_disjoint (dis.mono hs (member_middle hσ ht)),
    card_union_of_disjoint ((disjoint_fold_match σ).mono_right ht),Nat.add_assoc]

theorem inserted_touches (U M : Finset J) (dis : Disjoint U M)
    (u : J → Option ChangeType) (hu : markedSites u ⊆ U) (hn : (markedSites u).Nonempty)
    (σ : J → MeanSupport.Coarse) (hσ : supportedInside σ M) (T : Finset J) (ht : T⊆matchingMask σ) :
    ¬Disjoint (markedSites (insertMiddle u σ T)) U := by
  obtain ⟨a,ha⟩ := hn
  have he : a∉foldMask σ∪T := fun h => disjoint_left.mp dis (hu ha) (member_middle hσ ht h)
  exact not_disjoint_iff.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,by simpa only [insertMiddle,ite_eq_right he] using (mem_filter.mp ha).2⟩,hu ha⟩

theorem recover_upper (U M : Finset J) (dis : Disjoint U M)
    (u : J → Option ChangeType) (hu : markedSites u ⊆ U)
    (σ : J → MeanSupport.Coarse) (hσ : supportedInside σ M) (T : Finset J) (ht : T⊆matchingMask σ) :
    (fun a => if a∈U then insertMiddle u σ T a else none)=u := by
  funext a
  by_cases ha : a∈U
  · have no : a∉foldMask σ∪T := fun h => disjoint_left.mp dis ha (member_middle hσ ht h)
    simp [ha,insertMiddle,no]
  · rw [ite_eq_right ha]
    cases h : u a with
    | none => rfl
    | some e => exact False.elim (ha (hu (mem_filter.mpr ⟨mem_univ _,by simp [h]⟩)))

theorem recover_matching (U M : Finset J) (dis : Disjoint U M)
    (u : J → Option ChangeType) (hu : markedSites u ⊆ U)
    (σ : J → MeanSupport.Coarse) (hσ : supportedInside σ M) (T : Finset J) (ht : T⊆matchingMask σ) :
    matchingMask σ ∩ skewSites (insertMiddle u σ T)=T := by
  rw [split_skews]
  ext a
  constructor
  · intro ha
    obtain ⟨hm,hs⟩ := mem_inter.mp ha
    rcases mem_union.mp hs with hs|hs
    · have hU : a∈U := hu (mem_filter.mpr ⟨mem_univ _,by simp only [(mem_filter.mp hs).2,Option.isSome_some]⟩)
      have hM := hσ a ((mem_filter.mp hm).2 ▸ (by decide : MeanSupport.Coarse.matching≠.inactive))
      exact False.elim (disjoint_left.mp dis hU hM)
    · exact (mem_union.mp hs).resolve_left (fun hf => disjoint_left.mp (disjoint_fold_match σ) hf hm)
  · intro ha
    exact mem_inter.mpr ⟨ht ha,mem_union_right _ (mem_union_right _ ha)⟩

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
