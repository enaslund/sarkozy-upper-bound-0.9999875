module

public import Supplement.PhysicalUpperLineDenseDisjoint
import all Supplement.PhysicalUpperLineDenseGramTest

/-! A uniform bound for the two-step conditional expectation on mean-zero
functions. It uses the two-step law on positive marginal support. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
open Finset Sarkozy.F7Repair
variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem abs_condA (ν : FiniteLaw (X×Y)) {C : ℝ} (g : SY ν→ℝ) (hg : ∀ y,|g y|≤C) (x : SX ν) :
    |condA ν g x|≤C := by
  rw [condA_apply,abs_div,abs_of_nonneg (mX_nonneg ν _)]
  apply (div_le_iff₀ (lt_of_le_of_ne (mX_nonneg ν _) x.2.symm)).mpr
  calc _ ≤ ∑ y : SY ν, |ν.weight (x.1,y.1)*g y| := abs_sum_le_sum_abs ..
       _ ≤ ∑ y : SY ν, ν.weight (x.1,y.1)*C := sum_le_sum fun y _ => by
              rw [abs_mul,abs_of_nonneg (ν.nonneg _)]
              exact mul_le_mul_of_nonneg_left (hg y) (ν.nonneg _)
       _ = _ := by rw [←sum_mul,sum_SY_weight,mul_comm]

theorem abs_condB (ν : FiniteLaw (X×Y)) {C : ℝ} (f : SX ν→ℝ) (hf : ∀ x,|f x|≤C) (y : SY ν) :
    |condB ν f y|≤C := by
  rw [condB_apply,abs_div,abs_of_nonneg (mY_nonneg ν _)]
  apply (div_le_iff₀ (lt_of_le_of_ne (mY_nonneg ν _) y.2.symm)).mpr
  calc _ ≤ ∑ x : SX ν, |ν.weight (x.1,y.1)*f x| := abs_sum_le_sum_abs ..
       _ ≤ ∑ x : SX ν, ν.weight (x.1,y.1)*C := sum_le_sum fun x _ => by
              rw [abs_mul,abs_of_nonneg (ν.nonneg _)]
              exact mul_le_mul_of_nonneg_left (hf x) (ν.nonneg _)
       _ = _ := by rw [←sum_mul,sum_SX_weight,mul_comm]

private theorem step_apply (ν : FiniteLaw (X×Y)) (g : SY ν→ℝ) (z : SY ν) :
    condB ν (condA ν g) z=(∑ t : SY ν,twoStep ν z t*g t)/mY ν z.1 := by
  rw [condB_apply]
  congr 1
  simp only [twoStep,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [condA_apply,mul_div_assoc',mul_sum,sum_div]
  apply sum_congr rfl
  intro t _
  ring

theorem sup_contraction (ν : FiniteLaw (X×Y)) (bad : SY ν→SY ν→Prop) [DecidableRel bad]
    (small : ∀ z,(∑ t,if bad z t then (resY ν).weight t else 0)≤1/64)
    (minor : ∀ z t,¬bad z t→63/64*(resY ν).weight z*(resY ν).weight t≤twoStep ν z t)
    (g : SY ν→ℝ) (center : (resY ν).expect g=0) {B : ℝ} (pos : 0≤B) (bound : ∀ t, |g t|≤B) (z : SY ν) :
    |condB ν (condA ν g) z| ≤ (1/16)*B := by
  let π := resY ν
  have row := absolute_row π _ (step_nonneg ν) (step_row ν) bad small minor z
  have eq : (∑ t : SY ν,twoStep ν z t*g t) =
      ∑ t : SY ν,(twoStep ν z t-π.weight z*π.weight t)*g t := by
    have zero : ∑ t : SY ν,π.weight t*g t = 0 := center
    simp only [sub_mul,sum_sub_distrib,mul_assoc,←mul_sum,zero,mul_zero,sub_zero]
  rw [step_apply,abs_div,abs_of_nonneg (mY_nonneg ν _)]
  apply (div_le_iff₀ (lt_of_le_of_ne (mY_nonneg ν _) z.2.symm)).mpr
  rw [eq]
  calc _ ≤ ∑ t : SY ν,|(twoStep ν z t-π.weight z*π.weight t)*g t| := abs_sum_le_sum_abs ..
       _ ≤ ∑ t : SY ν,|twoStep ν z t-π.weight z*π.weight t| * B := sum_le_sum fun t _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (bound t) (abs_nonneg _)
       _ ≤ _ := by
            rw [←sum_mul]
            exact (mul_le_mul_of_nonneg_right row pos).trans_eq (by change _*mY ν z.1*B=_; ring)
end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
