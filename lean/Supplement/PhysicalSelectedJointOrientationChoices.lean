module

public import Sarkozy.RecordExpansion.Monomials

/-! Changing the tags of a selection at fixed support and fixed sitewise
symmetric/skew assignment. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice

variable {J : Type} [Fintype J] [DecidableEq J] {T : J → Type}

namespace MatchingRetag

def parity (ω : Choice T) (a : J) := (ω a).map Prod.snd

noncomputable def word (ω : Choice T) (tags : ∀ a∈support ω, Fin 2 → T a) (j : Fin 2) : Choice T :=
  open Classical in fun a => if ha : a∈support ω then (ω a).map (fun te => (tags a ha j,te.2)) else none

variable (ω : Choice T) (tags : ∀ a∈support ω, Fin 2 → T a) (j : Fin 2)

omit [DecidableEq J] in
theorem mem_of_some {a : J} {t : T a} {e : ChangeType} (h : ω a=some (t,e)) : a∈support ω :=
  mem_filter.mpr ⟨mem_univ a,by simp only [h,Option.isSome_some]⟩

omit [DecidableEq J] in
theorem some_of_mem {a : J} (h : a∈support ω) : ∃ t e,ω a=some (t,e) := by
  obtain ⟨_,hm⟩ := mem_filter.mp h
  rcases he : ω a with _|⟨t,e⟩
  · simp only [he,Option.isSome_none,Bool.false_eq_true] at hm
  · exact ⟨t,e,rfl⟩

omit [DecidableEq J] in
theorem none_of_notMem {a : J} (h : a∉support ω) : ω a=none := by
  rcases he : ω a with _|⟨t,e⟩
  · rfl
  · exact False.elim (h (mem_of_some ω he))

theorem word_some {a : J} {t : T a} {e : ChangeType} (h : ω a=some (t,e)) :
    word ω tags j a=some (tags a (mem_of_some ω h) j,e) := by
  unfold word
  simp only [mem_of_some ω h,dite_true,h,Option.map_some]

theorem word_none {a : J} (h : a∉support ω) : word ω tags j a=none := dite_eq_right h

theorem word_parity : parity (word ω tags j)=parity ω := by
  funext a
  by_cases ha : a∈support ω
  · obtain ⟨t,e,ht⟩ := some_of_mem ω ha
    simp only [parity,word_some ω tags j ht,ht,Option.map_some]
  · simp only [parity,none_of_notMem ω ha,word_none ω tags j ha,Option.map_none]

theorem word_support : support (word ω tags j)=support ω := by
  ext a
  by_cases ha : a∈support ω
  · obtain ⟨t,e,ht⟩ := some_of_mem ω ha
    exact iff_of_true (mem_of_some _ (word_some ω tags j ht)) ha
  · exact iff_of_false (fun hh => by
      obtain ⟨t,e,ht⟩ := some_of_mem _ hh
      rw [word_none ω tags j ha] at ht
      contradiction) ha

theorem word_selection (hsel : IsSelection ω) : IsSelection (word ω tags j) := by
  refine ⟨(support_nonempty_iff _).mp ((word_support ω tags j).symm ▸ (support_nonempty_iff ω).mpr hsel.1),?_⟩
  have he : skewCount (word ω tags j)=skewCount ω := by
    unfold skewCount
    apply congrArg Finset.card
    apply filter_congr
    intro a _
    by_cases ha : a∈support ω
    · obtain ⟨t,e,ht⟩ := some_of_mem ω ha
      rw [word_some ω tags j ht,ht]
      cases e <;> rfl
    · rw [word_none ω tags j ha,none_of_notMem ω ha]
  rw [he]
  exact hsel.2

theorem word_law {K Y : J → Type} (zero : ∀ a,K a) (raw : ∀ a,T a → K a)
    (map : ∀ a,K a → Y a) (M : ∀ a,Fin 2 → Y a)
    (hm : ∀ a (ha : a∈support ω) k,map a (raw a (tags a ha k))=M a k) :
    ∀ a∈support (word ω tags j),map a ((word ω tags j a).elim (zero a) (fun te => raw a te.1))=M a j := by
  intro a ha
  have h : a∈support ω := word_support ω tags j ▸ ha
  obtain ⟨t,e,ht⟩ := some_of_mem ω h
  rw [word_some ω tags j ht]
  exact hm a h j

theorem monomial_eq (π : ∀ a,T a → ChangeType → ℝ) (hprice : ∀ a (ha : a∈support ω) j k e,
    π a (tags a ha j) e=π a (tags a ha k) e) (k : Fin 2) :
    monomial π (word ω tags j)=monomial π (word ω tags k) := by
  unfold monomial
  apply prod_congr rfl
  intro a _
  by_cases ha : a∈support ω
  · obtain ⟨t,e,ht⟩ := some_of_mem ω ha
    rw [word_some ω tags j ht,word_some ω tags k ht]
    exact hprice a ha j k e
  · rw [word_none ω tags j ha,word_none ω tags k ha]

end MatchingRetag
end Sarkozy.RecordInduction.Selected.Repair
