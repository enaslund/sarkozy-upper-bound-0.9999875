module

public import Supplement.PhysicalSelectedMiddleMatchingCoordinateLaw

/-! The actual positive, unaveraged witness that dominates both signs of
the two physical leading stars. Its two common chamber averages obey the
printed reserved-cut orders, including the joint independent-fibre reserve. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.FirstStagePaper
  Sarkozy.TheoremC Sarkozy.Envelopes Sarkozy.RecordExpansion Sarkozy.ClassData Sarkozy.EnvelopeSteps MatchingPair

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

noncomputable def placedEnvelope (w : Target.Weil) (b c : Blk) (s t : Bool) (W : Fin 3→Fin 3→ℚ) : SlotMeasure (Label b×Label c) :=
  ∑i,∑j,(W i j:ℝ) • coordLaw w b c s t i j

theorem placed_form (w : Target.Weil) (b c : Blk) (s t : Bool) (W : Fin 3→Fin 3→ℚ) (F G : JointHalf b c→ℝ) :
    reservedCut.form (placedEnvelope w b c s t W) F G=∑i,∑j,(W i j:ℝ)*reservedCut.form (coordLaw w b c s t i j) F G := by
  simp only [placedEnvelope,ReflectionCut.form,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem placed_quad (w : Target.Weil) (b c : Blk) (s t : Bool) (W : Fin 3→Fin 3→ℚ) (F : JointHalf b c→ℝ) :
    reservedCut.form (placedEnvelope w b c s t W) F F=∑i,∑j,(W i j:ℝ)*coordinateEnergy w s t (fun x y=>F (combine x y)) i j := by
  simp only [placed_form,coord_quad]

theorem placed_symmetry (w : Target.Weil) (b c : Blk) (s t : Bool) (W : Fin 3→Fin 3→ℚ) (F G : JointHalf b c→ℝ) :
    reservedCut.form (placedEnvelope w b c s t W) F G=reservedCut.form (placedEnvelope w b c s t W) G F := by
  simp only [placed_form,coord_symmetry w b c s t _ _ F G]

private theorem positive_from_abs {X : Type} [Fintype X] (P K : SlotMeasure X)
    (hp : ∀F G,reservedCut.form P F G=reservedCut.form P G F)
    (hk : ∀F G,reservedCut.form K F G=reservedCut.form K G F)
    (h : ∀F,|reservedCut.form K F F|≤reservedCut.form P F F) : reservedCut.Positive (P+K) ∧ reservedCut.Positive (P-K) := by
  constructor
  · refine ⟨fun F G=>?_,fun F=>?_⟩
    · exact congrArg₂ (·+·) (hp F G) (hk F G)
    · change 0≤reservedCut.form P F F+reservedCut.form K F F
      linarith only [(neg_le_abs (reservedCut.form K F F)).trans (h F)]
  · refine ⟨fun F G=>?_,fun F=>?_⟩
    · exact congrArg₂ (·-·) (hp F G) (hk F G)
    · exact sub_nonneg.mpr ((le_abs_self _).trans (h F))

theorem unaveraged_order (w : Target.Weil) (b c : Blk) (s t : Bool) :
    let P:=placedEnvelope w b c s t (weight s t)
    reservedCut.Positive (P+wordLaw w b c s t 0) ∧ reservedCut.Positive (P-wordLaw w b c s t 0) := by
  apply positive_from_abs _ _ (placed_symmetry w b c s t _) (word_symmetry w b c s t 0)
  intro F
  rw [placed_quad,word_quadratic]
  have h : ∀s i,act s 0 i=i := by decide +kernel
  simpa only [h] using raw_weight w s t 0 (fun x y=>F (combine x y))

theorem envelope_invariant_below (w : Target.Weil) (b c : Blk) (s t : Bool) :
    reservedCut.Below (placedEnvelope w b c s t (chamberWeight s t)) (varianceLaw w b c s t) := by
  refine ⟨fun F G=>?_,fun F=>?_⟩
  · have hv : reservedCut.form (varianceLaw w b c s t) F G=reservedCut.form (varianceLaw w b c s t) G F := by
      change (capQ (classIndex s t):ℝ)*(reservedCut.form (reservedCut.diagonalLaw _) F G-reservedCut.form (indepLaw reservedCut _) F G)=
        (capQ (classIndex s t):ℝ)*(reservedCut.form (reservedCut.diagonalLaw _) G F-reservedCut.form (indepLaw reservedCut _) G F)
      rw [reservedCut.form_diagonalLaw,reservedCut.form_diagonalLaw,form_indepLaw,form_indepLaw]
      simp only [mul_comm (F _) (G _)]
      ring
    exact congrArg₂ (·-·) hv (placed_symmetry w b c s t _ F G)
  · change 0≤(capQ (classIndex s t):ℝ)*(reservedCut.form (pairDiagonal w b c s t) F F-
      reservedCut.form (indepLaw reservedCut (jointHalfWeight w b c s t)) F F)-reservedCut.form (placedEnvelope w b c s t _) F F
    rw [placed_quad,mul_sub]
    exact sub_nonneg.mpr ((le_sub_iff_add_le).mpr (physical_pair_forms w (b:=b) (c:=c) s t F))

private theorem refl_sum (w : Target.Weil) {b c : Blk} (s t : Bool) (F : Half b→Half c→ℝ) :
    (∑i,∑j,(reflWeight s t i j:ℝ)*coordinateEnergy w s t F i j)≤(κHQ (classIndex s t):ℝ)*pairE w s t (fun x y=>F x y^2) := by
  have hγ : (0:ℝ)<frame^2 := by norm_num [frame]
  have hκ : (0:ℝ)≤(κHQ (classIndex s t):ℝ) := by cases s <;> cases t <;> norm_num [κHQ,classIndex]
  have hw i j : (reflWeight s t i j:ℝ)≤(κHQ (classIndex s t):ℝ)/frame^2 := by
    apply (le_div_iff₀ hγ).mpr
    rw [mul_comm]
    have h:=(Rat.cast_le (K:=ℝ)).mpr (reflection_weights s t i j)
    push_cast [gammaQ] at h
    exact h
  calc _≤((κHQ (classIndex s t):ℝ)/frame^2)*∑i,∑j,coordinateEnergy w s t F i j := by
         simp only [mul_sum]
         exact sum_le_sum fun i _=>sum_le_sum fun j _=>mul_le_mul_of_nonneg_right (hw i j) (coordinate_nonneg w s t F i j)
       _≤((κHQ (classIndex s t):ℝ)/frame^2)*(frame^2*pairE w s t (fun x y=>F x y^2)) :=
         mul_le_mul_of_nonneg_left (coordinate_frame w s t F) (div_nonneg hκ hγ.le)
       _=_ := by rw [←mul_assoc,div_mul_cancel₀ _ hγ.ne']

theorem envelope_reflected_below (w : Target.Weil) (b c : Blk) (s t : Bool) :
    reservedCut.Below (placedEnvelope w b c s t (reflWeight s t)) ((κHQ (classIndex s t):ℝ) • pairDiagonal w b c s t) := by
  refine ⟨fun F G=>?_,fun F=>?_⟩
  · have h : reservedCut.form (pairDiagonal w b c s t) F G=reservedCut.form (pairDiagonal w b c s t) G F :=
      by
        simp only [pairDiagonal,reservedCut.form_diagonalLaw,mul_comm (F _) (G _)]
    exact congrArg₂ (·-·) (congrArg (fun x=>(κHQ (classIndex s t):ℝ)*x) h) (placed_symmetry w b c s t _ F G)
  · change 0≤(κHQ (classIndex s t):ℝ)*reservedCut.form (reservedCut.diagonalLaw (jointHalfWeight w b c s t)) F F-reservedCut.form (placedEnvelope w b c s t _) F F
    rw [placed_quad,reservedCut.form_diagonalLaw,joint_expectation]
    simpa only [pow_two] using sub_nonneg.mpr (refl_sum w s t (fun x y=>F (combine x y)))

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
