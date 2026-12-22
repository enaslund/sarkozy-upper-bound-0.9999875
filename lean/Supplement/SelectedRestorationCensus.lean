module

public import Supplement.SelectedRestorationCensusCaps
public import Supplement.SelectedRestorationCensusRows
public import Supplement.SelectedRestorationCensusSigns

/-! Signs of the real restoration margin on all quartic multisets of the
33 selected pieces, at both exponents in the manuscript. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Restoration.Census

theorem baseline_signs : negativeCount false = 3197 ∧ positiveCount false = 55708 ∧
    ∀ q ∈ quartics, raw false q ≠ 0 := real_counts baseline_checked

theorem selected_signs : negativeCount true = 5755 ∧ positiveCount true = 53150 ∧
    ∀ q ∈ quartics, raw true q ≠ 0 := real_counts selected_checked

theorem quartet_count : quartics.length = 58905 :=
  total_of_counts quartics (sign false) baseline_checked

/-- The actual three-branch restoration with the rounded mass used for the sign census. -/
noncomputable def quartetGain (final : Bool) (q : Quartet) (M χ : ℝ) : ℝ :=
  gain (four (cap final) q) (four (fun i => ((data i).mass:ℝ)/massScale) q-1) M χ

theorem quartetGain_zero_iff (final : Bool) (q : Quartet) (M χ : ℝ) (hM : 1 ≤ M) (hχ : 0 ≤ χ) :
    quartetGain final q M χ = 0 ↔ raw final q ≤ 0 := by
  let C := four (cap final) q
  let h := four (fun i => ((data i).mass:ℝ)/massScale) q-1
  have hc : 0 ≤ C := by
    dsimp only [C,four,cap]
    positivity
  change gain C h M χ = 0 ↔ 1-(C-1)*h ≤ 0
  refine ⟨?_,gain_zero hc hM hχ⟩
  intro zero
  by_contra! pos
  have hl : 0 < clipped C h := pos.trans_le (le_max_right ..)
  have first : clipped C h/M ≤ gain C h M χ := le_max_left ..
  rw [zero] at first
  exact (div_pos hl (by linarith : 0 < M)).not_ge first

open scoped Classical in
/-- The same census counts zero gains for any admissible distortion and
chi-square prices, including prices which depend on the multiset. -/
theorem zero_gain_count (final : Bool) (M χ : Quartet → ℝ)
    (hM : ∀ q ∈ quartics, 1 ≤ M q) (hχ : ∀ q ∈ quartics, 0 ≤ χ q) :
    (quartics.countP fun q => decide (quartetGain final q (M q) (χ q) = 0)) =
      if final then 5755 else 3197 := by
  classical
  have nz (q : Quartet) (hq : q ∈ quartics) : raw final q ≠ 0 := by
    cases final
    · exact baseline_signs.2.2 q hq
    · exact selected_signs.2.2 q hq
  have eq : (quartics.countP fun q => decide (quartetGain final q (M q) (χ q) = 0)) =
      negativeCount final := by
    apply List.countP_congr
    intro q hq
    simpa only [decide_eq_true_eq] using ((quartetGain_zero_iff final q _ _ (hM q hq) (hχ q hq)).trans
      (le_iff_lt_or_eq.trans (or_iff_left (nz q hq))))
  cases final
  · exact eq.trans baseline_signs.1
  · exact eq.trans selected_signs.1

end Sarkozy.RecordInduction.Selected.Restoration.Census
