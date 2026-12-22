module

public import Supplement.SelectedRestorationCensusCounts

/-! The checked integer signs determine the counts of strict real signs,
including exclusion of every zero-margin case. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Restoration.Census

noncomputable def negativeCount (final : Bool) : ℕ := by
  classical
  exact quartics.countP fun q => decide (raw final q < 0)

noncomputable def positiveCount (final : Bool) : ℕ := by
  classical
  exact quartics.countP fun q => decide (0 < raw final q)

private theorem sign_spec {final : Bool} {q : Quartet} (hn : sign final q ≠ .eq) :
    (sign final q = .lt ↔ raw final q < 0) ∧ (sign final q = .gt ↔ 0 < raw final q) ∧ raw final q ≠ 0 := by
  by_cases neg : lowerNegative final q
  · have h := negative_of_lower neg
    simp [sign,neg,h,h.not_gt,h.ne]
  · by_cases pos : upperPositive final q
    · have h := positive_of_upper pos
      simp [sign,neg,pos,h,h.not_gt,h.ne']
    · exact False.elim (hn (by simp [sign,neg,pos]))

open scoped Classical in
private theorem real_counts_for {X : Type} (xs : List X) (tag : X → Ordering) (value : X → ℝ)
    (valid : ∀ x, tag x ≠ .eq →
      (tag x = .lt ↔ value x < 0) ∧ (tag x = .gt ↔ 0 < value x) ∧ value x ≠ 0)
    {neg pos : ℕ} (checked : counts (xs.map tag) = (neg,0,pos)) :
    (xs.countP fun x => decide (value x < 0)) = neg ∧ (xs.countP fun x => decide (0 < value x)) = pos ∧
    ∀ x ∈ xs, value x ≠ 0 := by
  rw [counts_spec] at checked
  have zero : (xs.map tag).count .eq = 0 := congrArg (fun v : ℕ × ℕ × ℕ => v.2.1) checked
  have clean (x : X) (hx : x ∈ xs) : tag x ≠ .eq :=
    fun h => (List.count_eq_zero.mp zero) (List.mem_map.mpr ⟨x,hx,h⟩)
  refine ⟨?_,?_,fun x hx => (valid x (clean x hx)).2.2⟩
  · have h : (xs.map tag).count .lt = neg := congrArg (fun v : ℕ × ℕ × ℕ => v.1) checked
    apply Eq.trans _ h
    rw [List.count_eq_countP,List.countP_map]
    exact List.countP_congr fun x hx => by simpa using (valid x (clean x hx)).1.symm
  · have h : (xs.map tag).count .gt = pos := congrArg (fun v : ℕ × ℕ × ℕ => v.2.2) checked
    apply Eq.trans _ h
    rw [List.count_eq_countP,List.countP_map]
    exact List.countP_congr fun x hx => by simpa using (valid x (clean x hx)).2.1.symm

theorem real_counts {final : Bool} {neg pos : ℕ}
    (checked : counts (quartics.map (sign final)) = (neg,0,pos)) :
    negativeCount final = neg ∧ positiveCount final = pos ∧ ∀ q ∈ quartics, raw final q ≠ 0 := by
  classical
  exact real_counts_for quartics (sign final) (raw final) (fun _ => sign_spec) checked

private theorem length_tags (tags : List Ordering) :
    tags.length = tags.count .lt + tags.count .eq + tags.count .gt := by
  induction tags with
  | nil => rfl
  | cons t ts ih => cases t <;> simp <;> omega

theorem total_of_counts {X : Type} (xs : List X) (tag : X → Ordering) {neg pos : ℕ}
    (checked : counts (xs.map tag) = (neg,0,pos)) : xs.length = neg+pos := by
  rw [counts_spec] at checked
  have sum := congrArg (fun v : ℕ × ℕ × ℕ => v.1+v.2.1+v.2.2) checked
  simpa only [List.length_map,add_zero] using (length_tags (xs.map tag)).trans sum

end Sarkozy.RecordInduction.Selected.Restoration.Census
