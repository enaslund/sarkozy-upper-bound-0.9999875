module

public import Supplement.PhysicalSelectedMiddleMatchingSignedWeights

/-! Published EE lower and upper leading comparisons, with the same variance
reserve, after averaging the two native signed stars in a common chamber. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.FirstStagePaper
  Sarkozy.TheoremC Sarkozy.ClassData Sarkozy.RecordExpansion Sarkozy.EnvelopeSteps MatchingPair
open scoped BigOperators

set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

noncomputable def signedPair (w : Target.Weil) {b c : Blk} (s t : Bool) (F : Half b→Half c→ℝ) :=
  (∑ k,rawChamber w s t k F)/6

theorem signed_pair_envelope (w : Target.Weil) {b c : Blk} (s t : Bool) (F : Half b→Half c→ℝ) :
    |signedPair w s t F|≤envelope w s t F := by
  rw [signedPair,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤6),div_le_iff₀ (by norm_num)]
  calc _ ≤ ∑k,|rawChamber w s t k F| := abs_sum_le_sum_abs ..
       _ ≤ ∑k,∑i,∑j,(weight s t (act s k i) (act t k j):ℝ)*coordinateEnergy w s t F i j :=
         sum_le_sum fun k _=>raw_weight w s t k F
       _ = ∑i,∑j,∑k,(weight s t (act s k i) (act t k j):ℝ)*coordinateEnergy w s t F i j := by
         rw [sum_comm]
         exact sum_congr rfl fun _ _=>sum_comm
       _ = _ := by
         have hc i j : (chamberWeight s t i j:ℝ)=(∑k,(weight s t (act s k i) (act t k j):ℝ))/6 := by
           unfold chamberWeight
           push_cast
           rfl
         simp only [envelope,hc,sum_mul,div_eq_mul_inv,coordinateEnergy]
         exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring

/-- Either endpoint projection can be removed, on the original physical half
laws, before paying the printed aligned or crossed class cap. -/
theorem signed_pair_variance (w : Target.Weil) {b c : Blk} (s t : Bool) (F : Half b→Half c→ℝ)
    (A : Half b→ℝ) (B : Half c→ℝ) :
    |signedPair w s t F|≤(capQ (classIndex s t):ℝ)*pairE w s t (fun x y=>(F x y-A x-B y)^2) :=
  (signed_pair_envelope w s t F).trans (physical_envelope_variance w s t F A B)

/-- The averaged signed tensor of the two physical leading stars fits below
the advertised native diagonal-minus-independent form on the complete pair
of matching halves. Both signs and all four orientation words are included. -/
theorem signed_pair_forms (w : Target.Weil) {b c : Blk} (s t : Bool) (F : JointHalf b c→ℝ) :
    let m := jointHalfWeight w b c s t
    |signedPair w s t (fun x y=>F (combine x y))|+(capQ (classIndex s t):ℝ)*reservedCut.form (indepLaw reservedCut m) F F ≤
      (capQ (classIndex s t):ℝ)*reservedCut.form (reservedCut.diagonalLaw m) F F :=
  (add_le_add_left (signed_pair_envelope w s t (fun x y=>F (combine x y))) _).trans (physical_pair_forms w s t F)

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
