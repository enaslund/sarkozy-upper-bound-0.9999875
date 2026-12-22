module

public import Supplement.PhysicalSelectedMiddleMatchingCoordinateEnergy
public import Sarkozy.ClassData.CostData

/-! The printed R₅-only background cap for both matching-pair classes,
checked at the actual prime floor with the original exact witness weights. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.FirstStagePaper
  Sarkozy.TheoremC Sarkozy.ClassData MatchingPair
open scoped BigOperators

set_option synthInstance.maxSize 1024
set_option maxRecDepth 12000
set_option exponentiation.threshold 1024

def reflWeight (s t : Bool) (i j : Fin 3) : ℚ :=
  (weight s t (act s 0 i) (act t 0 j)+weight s t (act s 1 i) (act t 1 j))/2

set_option maxHeartbeats 0 in
theorem reflection_weights : ∀s t i j,gammaQ^2*reflWeight s t i j≤κHQ (classIndex s t) := by decide +kernel

private theorem reflected_raw (w : Target.Weil) {b c : Blk} (s t : Bool) (F : Half b→Half c→ℝ) :
    |(rawChamber w s t 0 F+rawChamber w s t 1 F)/2| ≤
      ∑i,∑j,(reflWeight s t i j:ℝ)*coordinateEnergy w s t F i j := by
  rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  apply (div_le_div_of_nonneg_right ((abs_add_le ..).trans (add_le_add (raw_weight w s t 0 F) (raw_weight w s t 1 F))) (by norm_num : (0:ℝ)≤2)).trans_eq
  have he i j : (reflWeight s t i j:ℝ)=((weight s t (act s 0 i) (act t 0 j):ℝ)+(weight s t (act s 1 i) (act t 1 j):ℝ))/2 := by
    unfold reflWeight
    push_cast
    rfl
  simp only [he,←sum_add_distrib,sum_div]
  exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring

theorem two_chamber_cap (w : Target.Weil) {b c : Blk} (s t : Bool) (F : Half b→Half c→ℝ) :
    |(rawChamber w s t 0 F+rawChamber w s t 1 F)/2| ≤
      (κHQ (classIndex s t):ℝ)*pairE w s t (fun x y=>F x y^2) := by
  have hγ : (0:ℝ)<frame^2 := by norm_num [frame]
  have hκ : (0:ℝ)≤(κHQ (classIndex s t):ℝ) := by cases s <;> cases t <;> norm_num [κHQ,classIndex]
  have hw i j : (reflWeight s t i j:ℝ)≤(κHQ (classIndex s t):ℝ)/frame^2 := by
    apply (le_div_iff₀ hγ).mpr
    rw [mul_comm]
    have h:=(Rat.cast_le (K:=ℝ)).mpr (reflection_weights s t i j)
    push_cast [gammaQ] at h
    exact h
  apply (reflected_raw w s t F).trans
  calc _ ≤ ((κHQ (classIndex s t):ℝ)/frame^2)*∑i,∑j,coordinateEnergy w s t F i j := by
         simp only [mul_sum]
         exact sum_le_sum fun i _=>sum_le_sum fun j _=>mul_le_mul_of_nonneg_right (hw i j) (coordinate_nonneg w s t F i j)
       _ ≤ ((κHQ (classIndex s t):ℝ)/frame^2)*(frame^2*pairE w s t (fun x y=>F x y^2)) :=
         mul_le_mul_of_nonneg_left (coordinate_frame w s t F) (div_nonneg hκ hγ.le)
       _ = _ := by rw [←mul_assoc,div_mul_cancel₀ _ hγ.ne']

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
