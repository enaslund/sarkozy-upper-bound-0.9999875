module

public import Supplement.PhysicalSelectedFiniteUpperRawGram
public import Supplement.PhysicalSelectedFiniteUpperMasks

/-! Sum conductor prices of sign-labelled comparison changes meeting the
upper blocks. Symmetric and skew changes at one site are alternatives. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice
open Classical
variable {J : Type} [Fintype J] [DecidableEq J]

private noncomputable def choicesOn (s : Finset J) :=
  univ.filter (fun κ : J → Option ChangeType => markedSites κ ⊆ s)

noncomputable def priceSlot (p : J → ChangeType → ℝ) (a : J) : Option ChangeType → ℝ
  | none => 1
  | some e => p a e

private theorem on_sum (p : J → ChangeType → ℝ) (s : Finset J) :
    (∑ κ∈choicesOn s, ∏a,priceSlot p a (κ a)) = ∏a∈s,(1+(p a .sym+p a .skew)) := by
  let F (a : J) := fun o : Option ChangeType => if a∈s ∨ o=none then priceSlot p a o else 0
  have term (κ : J → Option ChangeType) :
      (∏a,F a (κ a)) = if markedSites κ ⊆ s then ∏a,priceSlot p a (κ a) else 0 := by
    by_cases hs : markedSites κ ⊆ s
    · rw [ite_eq_left hs]
      apply prod_congr rfl
      intro a _
      cases h : κ a with
      | none => simp [F]
      | some e =>
        have ha := hs (show a∈markedSites κ by simp [markedSites,h])
        simp [F,ha]
    · rw [ite_eq_right hs]
      obtain ⟨a,ha,hn⟩ := not_subset.mp hs
      have ne : κ a ≠ none := by intro h; simp [markedSites,h] at ha
      exact prod_eq_zero (mem_univ a) (by simp [F,hn,ne])
  have one (a : J) : (∑o,F a o) = if a∈s then 1+(p a .sym+p a .skew) else 1 := by
    by_cases h : a∈s <;> simp [F,h,Fintype.sum_option,sum_changeType,priceSlot]
  simp only [choicesOn,sum_filter,←term,←Fintype.prod_sum,one]
  rw [←prod_filter]
  simp

private theorem choices_subset {u s : Finset J} (sub : u ⊆ s) : choicesOn u ⊆ choicesOn s :=
  fun _ h => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp h).2).trans sub⟩

/-- Completing sign-labelled changes on an allowed collection of supports.
Every contributing word touches an upper site; dropping its sign-parity
restriction only enlarges this positive sum. -/
theorem touching_price_le {s u : Finset J} (hu : u ⊆ s) (K : Finset (J → Option ChangeType))
    (hK : ∀ κ∈K,markedSites κ ⊆ s ∧ ¬Disjoint (markedSites κ) u)
    (p : J → ChangeType → ℝ) (hp : ∀ a e,0 ≤ p a e) :
    (∑ κ∈K,∏a,priceSlot p a (κ a)) ≤
      (∏a∈s \ u,(1+(p a .sym+p a .skew)))*((∏a∈u,(1+(p a .sym+p a .skew)))-1) := by
  let F := fun κ : J → Option ChangeType => ∏ a,priceSlot p a (κ a)
  have incl : K ⊆ choicesOn s \ choicesOn (s \ u) := by
    intro κ hk
    obtain ⟨hs,hn⟩ := hK κ hk
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hs⟩,?_⟩
    intro bad
    exact hn (disjoint_left.mpr (fun a ha => (mem_sdiff.mp ((mem_filter.mp bad).2 ha)).2))
  have pos (κ : J → Option ChangeType) : 0 ≤ F κ := by
    apply prod_nonneg; intro a _
    cases κ a with
    | none => exact zero_le_one
    | some e => exact hp a e
  have sum := sum_le_sum_of_subset_of_nonneg (f:=F) incl (fun κ _ _ => pos κ)
  rw [sum_sdiff_eq_sub (choices_subset (sdiff_subset : s \ u ⊆ s))] at sum
  dsimp only [F] at sum
  rw [on_sum,on_sum,←prod_sdiff hu] at sum
  rw [mul_sub,mul_one]
  exact sum

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
