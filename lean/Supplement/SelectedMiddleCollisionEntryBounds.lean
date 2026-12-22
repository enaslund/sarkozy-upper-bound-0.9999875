module

public import Supplement.SelectedMiddleCollisionPaley

/-! Physical Gram entry bounds for the five signed maps in the middle fold. -/

@[expose] public section

namespace Sarkozy.RecordInduction.VerifiedFold

open Finset Sarkozy.PrimeGram Sarkozy.SignedComponents
open Sarkozy.MiddleRecords (a5 b5 gram01_le gram02_le gram03_le gram04_le gram13_le)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)

noncomputable def largeEntry (p : ℝ) := a5 (1/p) (1/√p)
noncomputable def smallEntry (p : ℝ) := b5 (1/p) (1/√p)

private theorem costs {p : ℝ} (hp : 19 ≤ p) :
    pairGramCost p (p-2) (-1) ≤ smallEntry p ∧
    pairGramCost p (p-2) (p-2) ≤ largeEntry p ∧
    pairGramCost p (-1) 1 ≤ smallEntry p ∧
    pairGramCost p (-1) (p-2) ≤ largeEntry p ∧
    1/(p-2) ≤ smallEntry p := by
  have hs : 4 ≤ √p := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hp0 : p ≠ 0 := by linarith
  have h1 : p-1 ≠ 0 := by linarith
  have h2 : p-2 ≠ 0 := by linarith
  have h01 := gram01_le hs
  have h02 := gram02_le hs
  have h03 := gram03_le hs
  have h04 := gram04_le hs
  have h13 := gram13_le hs
  rw [Real.sq_sqrt (by linarith : 0 ≤ p)] at h01 h02 h03 h04 h13
  have he : √((1/(p-2))^2 + 1/p * 0^2) = 1/(p-2) := by
    simp only [zero_pow two_ne_zero,mul_zero,add_zero]
    apply Real.sqrt_sq
    exact one_div_nonneg.mpr (by linarith)
  rw [he] at h13
  refine ⟨?_,?_,?_,?_,h13⟩
  · refine le_trans (le_of_eq ?_) h01
    unfold pairGramCost
    congr 1
    field_simp
  · refine le_trans (le_of_eq ?_) h02
    unfold pairGramCost
    congr 1
    field_simp
  · refine le_trans (le_of_eq ?_) h03
    unfold pairGramCost
    congr 1
    field_simp
  · refine le_trans (le_of_eq ?_) h04
    unfold pairGramCost
    congr 1
    field_simp

noncomputable def fieldLength (w : F → ℝ) := √(uip w w)

/-- The physical Gram form of two of the five signed coordinate features. -/
noncomputable def featureGram (a b : Fin 5) (u v : F → ℝ) := Enu (fun x =>
  (featureWeight x a * featureWeight x b) * (u (x (featureCoord a)) * v (x (featureCoord b))))

private theorem reflect_form (W : (Fin 3 → F) → ℝ) (u v : F → ℝ) :
    Enu (fun x => W (reflectHalf x) * (u (x 2) * v (x 1))) =
      Enu (fun x => W x * (u (-x 0) * v (-x 1))) := by
  rw [Enu_foldPair21 W (fun a b => u a * v b),Enu_foldPair01 W (fun a b => u (-a) * v (-b))]

omit [DecidableEq F] in
private theorem length_reflect (u : F → ℝ) : fieldLength (fun a => u (-a)) = fieldLength u := by
  unfold fieldLength uip
  congr 2
  exact Fintype.sum_equiv (Equiv.neg F) _ _ (fun _ => rfl)

private theorem forms_reversed (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (u v : F → ℝ) :
    Enu (fun x => u (x 2) * v (x 1)) =
      collisionPairForm (pF-2) (-1) (fun a => u (-a)) (fun a => v (-a)) ∧
    Enu (fun x => kSign x * (u (x 2) * v (x 1))) =
      collisionPairForm (-1) (pF-2) (fun a => u (-a)) (fun a => v (-a)) ∧
    Enu (fun x => hSign x * (u (x 2) * v (x 1))) =
      collisionPairForm (-1) 1 (fun a => u (-a)) (fun a => v (-a)) := by
  obtain ⟨h0,hk,hh⟩ := physical_pair01_forms hR h3 (fun a => u (-a)) (fun a => v (-a))
  refine ⟨?_,?_,?_⟩
  · simpa only [one_mul] using (reflect_form (fun _ => 1) u v).trans (by simpa only [one_mul] using h0)
  · simpa only [hSign_reflect] using (reflect_form hSign u v).trans hh
  · simpa only [kSign_reflect] using (reflect_form kSign u v).trans hk

/-- The comparison matrix for the Gram of the five physical features, in their stated order. -/
noncomputable def featureBudget (p : ℝ) : Fin 5 → Fin 5 → ℝ :=
  let a := largeEntry p
  let b := smallEntry p
  ![![1,b,a,b,a],![b,1,b,b,b],![a,b,1,a,b],![b,b,a,1,b],![a,b,b,b,1]]

private theorem featureGram_comm (i j : Fin 5) (u v : F → ℝ) :
    featureGram i j u v = featureGram j i v u := by
  unfold featureGram
  congr 1; funext x; ring

private theorem seqGram (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (h19 : 19 ≤ Fintype.card F) (u v : F → ℝ) :
    |Enu (fun x => kSign x * (u (x 1) * v (x 1)))| ≤ smallEntry pF * (fieldLength u * fieldLength v) ∧
    |Enu (fun x => hSign x * (u (x 1) * v (x 1)))| ≤ smallEntry pF * (fieldLength u * fieldLength v) ∧
    |Enu (fun x => (hSign x*kSign x) * (u (x 1) * v (x 1)))| ≤ smallEntry pF * (fieldLength u * fieldLength v) := by
  have hp : (19:ℝ) ≤ pF := by exact_mod_cast h19
  have hn : 0 ≤ 1/(pF-2) := one_div_nonneg.mpr (by linarith)
  have hcs := Real.abs_le_sqrt (uip_sq_le u v)
  rw [Real.sqrt_mul (uip_self_nonneg u)] at hcs
  have e : (∑ z, u z * v z)/pF = uip u v := by unfold uip; ring
  obtain ⟨h1,h2,h3'⟩ := physical_same_coordinate_grams hR h3 h19 (fun z => u z*v z)
  rw [e] at h1 h2 h3'
  have hcost := (costs hp).2.2.2.2
  have hb : 1/(pF-2) * |uip u v| ≤ smallEntry pF * (fieldLength u * fieldLength v) :=
    mul_le_mul hcost hcs (abs_nonneg _) (hn.trans hcost)
  rw [h1,h2,h3',show -1/(pF-2) = -(1/(pF-2)) by ring]
  simpa only [abs_mul, abs_neg,abs_of_nonneg hn,and_self] using (show _ ∧ _ ∧ _ from ⟨hb,hb,hb⟩)

private theorem pairBounds (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (h19 : 19 ≤ Fintype.card F) (u v : F → ℝ) (hv : ∑ b, v b = 0) :
    |collisionPairForm (pF-2) (-1) u v| ≤ smallEntry pF * (fieldLength u * fieldLength v) ∧
    |collisionPairForm (pF-2) (pF-2) u v| ≤ largeEntry pF * (fieldLength u * fieldLength v) ∧
    |collisionPairForm (-1) 1 u v| ≤ smallEntry pF * (fieldLength u * fieldLength v) ∧
    |collisionPairForm (-1) (pF-2) u v| ≤ largeEntry pF * (fieldLength u * fieldLength v) := by
  have hp : (19:ℝ) ≤ pF := by exact_mod_cast h19
  obtain ⟨h1,h2,h3',h4,_⟩ := costs hp
  have h (A B c : ℝ) (hc : pairGramCost pF A B ≤ c) :=
    (collisionPairForm_bound hR h3 h19 A B u v hv).trans
      (mul_le_mul_of_nonneg_right hc (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  exact ⟨h _ _ _ h1,h _ _ _ h2,h _ _ _ h3',h _ _ _ h4⟩

/-- Every off-diagonal Gram entry satisfies the paper's assigned physical bound. -/
theorem featureGram_strict (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (h19 : 19 ≤ Fintype.card F) (i j : Fin 5) (hij : i < j)
    (u v : F → ℝ) (hu : ∑ b, u b = 0) (hv : ∑ b, v b = 0) :
    |featureGram i j u v| ≤ featureBudget pF i j * (fieldLength u * fieldLength v) := by
  obtain ⟨t01,t03,t04⟩ := physical_pair01_forms hR h3 u v
  have t02 := physical_pair02_form u v
  obtain ⟨c01,c02,c03,c04⟩ := pairBounds hR h3 h19 u v hv
  rw [←t01] at c01; rw [←t02] at c02; rw [←t03] at c03; rw [←t04] at c04
  obtain ⟨c13,c14,c34⟩ := seqGram hR h3 h19 u v
  have hsum (z : F → ℝ) (hz : ∑ a, z a = 0) : ∑ a, z (-a) = 0 :=
    (Fintype.sum_equiv (Equiv.neg F) _ _ (fun _ => rfl)).trans hz
  obtain ⟨c12,_,_,_⟩ := pairBounds hR h3 h19 (fun a => v (-a)) (fun a => u (-a)) (hsum u hu)
  obtain ⟨_,_,c24,c23⟩ := pairBounds hR h3 h19 (fun a => u (-a)) (fun a => v (-a)) (hsum v hv)
  rw [←(forms_reversed hR h3 v u).1,length_reflect,length_reflect] at c12
  rw [←(forms_reversed hR h3 u v).2.1,length_reflect,length_reflect] at c23
  rw [←(forms_reversed hR h3 u v).2.2,length_reflect,length_reflect] at c24
  fin_cases i <;> fin_cases j
  all_goals norm_num at hij
  · simpa [featureGram,featureWeight,featureCoord,featureBudget] using c01
  · simpa [featureGram,featureWeight,featureCoord,featureBudget] using c02
  · simpa [featureGram,featureWeight,featureCoord,featureBudget] using c03
  · simpa [featureGram,featureWeight,featureCoord,featureBudget] using c04
  · simpa [featureGram,featureWeight,featureCoord,featureBudget,mul_comm] using c12
  · simpa [featureGram,featureWeight,featureCoord,featureBudget] using c13
  · simpa [featureGram,featureWeight,featureCoord,featureBudget] using c14
  · simpa [featureGram,featureWeight,featureCoord,featureBudget] using c23
  · simpa [featureGram,featureWeight,featureCoord,featureBudget] using c24
  · simpa [featureGram,featureWeight,featureCoord,featureBudget,mul_comm] using c34

theorem featureBudget_symm (p : ℝ) (a b : Fin 5) : featureBudget p a b = featureBudget p b a := by
  fin_cases a <;> fin_cases b <;> rfl

/-- The full quadratic Gram on a family of five mean-zero functions. -/
theorem featureGram_all (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (h19 : 19 ≤ Fintype.card F) (U : Fin 5 → F → ℝ) (hU : ∀ i, ∑ b, U i b = 0) (i j : Fin 5) :
    |featureGram i j (U i) (U j)| ≤ featureBudget pF i j * (fieldLength (U i) * fieldLength (U j)) := by
  rcases lt_trichotomy i j with h|h|h
  · exact featureGram_strict hR h3 h19 i j h _ _ (hU _) (hU _)
  · subst j
    have e : featureGram i i (U i) (U i) =
        Enu (fun x => (featureWeight x i * U i (x (featureCoord i)))^2) := by
      unfold featureGram
      congr 1; funext x; ring
    rw [e,physical_feature_isometry hR h19]
    have he : (∑ a, (U i a)^2)/pF = uip (U i) (U i) := by unfold uip; simp only [sq]; ring
    have hd : featureBudget pF i i = 1 := by fin_cases i <;> rfl
    rw [hd,one_mul,he,abs_of_nonneg (uip_self_nonneg _),fieldLength,Real.mul_self_sqrt (uip_self_nonneg _)]
  · rw [featureGram_comm,featureBudget_symm,mul_comm (fieldLength _)]
    exact featureGram_strict hR h3 h19 j i h _ _ (hU _) (hU _)

end Sarkozy.RecordInduction.VerifiedFold
