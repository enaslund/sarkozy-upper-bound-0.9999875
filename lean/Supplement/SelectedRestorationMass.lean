module

public import Supplement.SelectedRestorationRegime
public import Sarkozy.MiddleRecords.MergePrices

/-! The rounded factors used by the restoration calculation dominate the
mass of the physical middle reference at each block's own least prime. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Restoration.Census

open Finset Sarkozy.PartV Sarkozy.MiddleRecords

private theorem starts : ∀ i : Fin 33, (CompletionData.record i).start = pieceStart i ∧
    1 ≤ pieceStart i := by decide +kernel

private theorem poly_mono (W : MiddleWeights) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    midPoly W r ≤ midPoly W s := by
  rw [←sum_midCoeff,←sum_midCoeff]
  apply sum_le_sum
  rintro ⟨b,t,φ⟩ _
  cases b
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs _) (W.v_nonneg _)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs _) (W.w_nonneg _)

private theorem rounded (i : Fin 33) :
    midPoly (pieceWeights i) (radius i:ℝ) ≤ assignedMass i := by
  have he := (masses_checked i).2
  have hq := Nat.le_ceil ((massScale:ℚ)*nonrootQ i)
  have hr : (massScale:ℝ)*(nonrootQ i:ℝ) ≤ (⌈(massScale:ℚ)*nonrootQ i⌉₊:ℝ) := by exact_mod_cast hq
  rw [nonroot_physical] at hr
  rw [assignedMass,le_div_iff₀ (by norm_num [massScale] : 0 < (massScale:ℝ)),he,Nat.cast_add]
  linarith only [hr]

theorem physical_mass_le (i : Fin 33) {b : ℕ} (hb : pieceStart i ≤ b) :
    midPoly (pieceWeights i) (1/Real.sqrt b) ≤ assignedMass i := by
  have hs := invSqrt_le_rX (starts i).2 (by exact_mod_cast hb : (pieceStart i:ℝ) ≤ (b:ℝ))
  have e : (radius i:ℝ) = rXof (pieceStart i) := by
    simp only [radius,(starts i).1,rXof,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  apply (poly_mono (pieceWeights i) (by positivity) (hs.trans_eq e.symm)).trans (rounded i)

/-- The bound controls the mass of the actual nonroot measure for every
choice of field laws at that block. -/
theorem physical_nonroot_mass {X : Type*} [Fintype X] [DecidableEq X]
    (F : MiddleFieldLaws X) (i : Fin 33) {b : ℕ} (hb : pieceStart i ≤ b) :
    Variance.middleNonroot F (pieceWeights i) (1/Real.sqrt b) (fun _ => 1) ≤ assignedMass i-1 := by
  rw [Variance.middleNonroot_mass]
  exact sub_le_sub_right (physical_mass_le i hb) 1

/-- The product upper bound in the common-chamber restoration lemma,
retaining each block's own least prime before taking the product. -/
theorem word_nonroot_mass (xs : List (Fin 33 × ℕ)) (h : ∀ t ∈ xs, pieceStart t.1 ≤ t.2) :
    (xs.map fun t => midPoly (pieceWeights t.1) (1/Real.sqrt t.2)).prod-1 ≤
      (xs.map fun t => assignedMass t.1).prod-1 := by
  apply sub_le_sub_right
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    simp only [List.map_cons,List.prod_cons]
    have hr (u : Fin 33 × ℕ) : 1 ≤ midPoly (pieceWeights u.1) (1/Real.sqrt u.2) := one_le_midPoly _ (by positivity)
    have h0 : 0 ≤ (xs.map fun u => midPoly (pieceWeights u.1) (1/Real.sqrt u.2)).prod := by
      apply List.prod_nonneg
      intro x hx
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      exact zero_le_one.trans (hr u)
    have ht := physical_mass_le t.1 (h t List.mem_cons_self)
    exact mul_le_mul ht (ih (fun u hu => h u (List.mem_cons_of_mem t hu))) h0
      (zero_le_one.trans ((hr t).trans ht))

end Sarkozy.RecordInduction.Selected.Restoration.Census
