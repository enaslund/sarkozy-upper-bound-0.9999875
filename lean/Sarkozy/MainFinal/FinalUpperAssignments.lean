module

public import Mathlib.Tactic

@[expose] public section

/-!
# Finite upper assignments at the final exponent

Section 33 prices the same cells at the final exponent. The reciprocal chord
bounds the integral in log coordinates. The external directed calculation
gives the two channel totals below their displayed upper bounds. The last
theorem realizes both padded assignments on the same finite family.
-/

namespace Sarkozy.MainFinal

/-- Convex chord bound used under the positive exponential integral. -/
theorem inv_le_logCellChord {u v t : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1 / ((1-t)*u + t*v) ≤ (1-t)/u + t/v := by
  have hc : 0 < (1-t)*u + t*v := by
    by_cases he : t = 1
    · simpa [he] using hv
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne ht' he)) hu) (mul_nonneg ht hv.le)
  field_simp [hu, hv, hc]
  nlinarith [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (v-u))]

/-- Enlarge each nonnegative charge in proportion, preserving its label. -/
theorem scale_upper_assignments {ι : Type*} [Fintype ι] (p : ι → ℝ) (k : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : 0 < ∑ i, p i) (hk : ∑ i, p i ≤ k) :
    ∃ q : ι → ℝ, (∀ i, p i ≤ q i) ∧ ∑ i, q i = k := by
  refine ⟨fun i => (k / ∑ j, p j) * p i, fun i => ?_, ?_⟩
  · calc p i = 1 * p i := (one_mul _).symm
         _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hs).2 (by simpa using hk)) (hp i)
  · rw [← Finset.mul_sum, div_mul_cancel₀ _ hs.ne']

/-- The finite symmetric and skew allowances common to the closing costs,
matching, joint credit and mean error; the tail is priced separately. -/
def finalUpperSym : ℝ := 0.0087191863880
def finalUpperSkew : ℝ := 0.0028685652556

theorem finalUpperAssignments_of_direct {ι : Type*} [Fintype ι] (s a : ι → ℝ)
    (hs : ∀ i, 0 ≤ s i) (ha : ∀ i, 0 ≤ a i)
    (hsPos : 0 < ∑ i, s i) (haPos : 0 < ∑ i, a i)
    (hsDirect : ∑ i, s i ≤ 0.008718625886) (haDirect : ∑ i, a i ≤ 0.002868387576) :
    ∃ S A : ι → ℝ, (∀ i, s i ≤ S i ∧ a i ≤ A i) ∧
      ∑ i, S i = finalUpperSym ∧ ∑ i, A i = finalUpperSkew := by
  obtain ⟨S, hS, eS⟩ := scale_upper_assignments s finalUpperSym hs hsPos
    (hsDirect.trans (by norm_num [finalUpperSym]))
  obtain ⟨A, hA, eA⟩ := scale_upper_assignments a finalUpperSkew ha haPos
    (haDirect.trans (by norm_num [finalUpperSkew]))
  exact ⟨S, A, fun i => ⟨hS i, hA i⟩, eS, eA⟩

end Sarkozy.MainFinal
