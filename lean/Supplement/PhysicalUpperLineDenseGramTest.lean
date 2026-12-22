module

public import Supplement.PhysicalUpperLineDenseTests

/-! A lower bound on the two-step weights away from shared labels gives
a centered norm estimate for the actual conditional expectation. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge

open Finset Sarkozy.F7Repair Sarkozy.Recentering
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The joint law of two right-hand halves drawn independently conditional
on the same left half. All sums and denominators use the actual supports. -/
noncomputable def twoStep (ν : FiniteLaw (X × Y)) (z w : SY ν) : ℝ :=
  ∑ x : SX ν, ν.weight (x.1,z.1) * ν.weight (x.1,w.1) / mX ν x.1

private theorem step_nonneg (ν : FiniteLaw (X × Y)) (z w : SY ν) : 0 ≤ twoStep ν z w :=
  sum_nonneg fun _ _ => div_nonneg (mul_nonneg (ν.nonneg _) (ν.nonneg _)) (mX_nonneg _ _)

private theorem step_symm (ν : FiniteLaw (X × Y)) (z w : SY ν) : twoStep ν z w = twoStep ν w z :=
  sum_congr rfl fun _ _ => by rw [mul_comm]

private theorem step_row (ν : FiniteLaw (X × Y)) (z : SY ν) :
    ∑ w, twoStep ν z w = (resY ν).weight z := by
  unfold twoStep
  rw [sum_comm]
  calc
    _ = ∑ x : SX ν, ν.weight (x.1,z.1) := sum_congr rfl fun x _ => by
      rw [← sum_div, ←mul_sum, sum_SY_weight]
      exact mul_div_cancel_right₀ _ x.2
    _ = _ := sum_SX_weight _ _

private theorem square_energy {V : Type*} [Fintype V] (μ : FiniteLaw V) (f : V → ℝ) :
    nrm μ f ^ 2 = ∑ z, μ.weight z * f z ^ 2 := by
  have pos : 0 ≤ ip μ f f := sum_nonneg fun i _ => mul_nonneg (μ.nonneg _) (mul_self_nonneg _)
  rw [nrm,Real.sq_sqrt pos]
  simp only [ip,FiniteLaw.expect,pow_two]

private theorem step_form (ν : FiniteLaw (X × Y)) (g : SY ν → ℝ) :
    ∑ z, ∑ w, twoStep ν z w * (g z*g w) = nrm (resX ν) (condA ν g)^2 := by
  rw [square_energy]
  simp only [twoStep,sum_mul]
  calc
    _ = ∑ z : SY ν, ∑ x : SX ν, ∑ w : SY ν,
        (ν.weight (x.1,z.1)*ν.weight (x.1,w.1)/mX ν x.1)*(g z*g w) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ x : SX ν, ∑ z, ∑ w,
        (ν.weight (x.1,z.1)*g z)*(ν.weight (x.1,w.1)*g w)/mX ν x.1 := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by
      apply sum_congr rfl
      intro x _
      simp only [←sum_div, ←mul_sum, ←sum_mul]
      change _ = mX ν x.1 * ((∑ z : SY ν, ν.weight (x.1,z.1)*g z) / mX ν x.1)^2
      field_simp [x.2]

private theorem absolute_row {V : Type*} [Fintype V] (μ : FiniteLaw V)
    (P : V → V → ℝ) (nonneg : ∀ z w, 0 ≤ P z w) (row : ∀ z, ∑ w, P z w = μ.weight z)
    (bad : V → V → Prop) [DecidableRel bad]
    (small : ∀ z, (∑ w, if bad z w then μ.weight w else 0) ≤ 1/64)
    (minor : ∀ z w, ¬bad z w → 63/64*μ.weight z*μ.weight w ≤ P z w) (z : V) :
    ∑ w, |P z w - μ.weight z*μ.weight w| ≤ (1/16)*μ.weight z := by
  have term (w) : |P z w - μ.weight z*μ.weight w| ≤
      (P z w - μ.weight z*μ.weight w) + 2*μ.weight z*
        ((1/64)*μ.weight w + if bad z w then μ.weight w else 0) := by
    have nm := mul_nonneg (μ.nonneg z) (μ.nonneg w)
    apply abs_le.mpr
    by_cases h : bad z w
    · rw [ite_eq_left h]
      constructor <;> nlinarith only [nonneg z w, nm]
    · rw [ite_eq_right h]
      constructor <;> nlinarith only [minor z w h,nm]
  apply (sum_le_sum fun w _ => term w).trans
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,sum_add_distrib,←mul_sum,row,μ.total]
  nlinarith only [mul_le_mul_of_nonneg_left (small z) (μ.nonneg z)]

private theorem centered_energy_bound {V : Type*} [Fintype V] (μ : FiniteLaw V)
    (P : V → V → ℝ) (symm : ∀ z w, P z w=P w z)
    (row : ∀ z, ∑ w, |P z w-μ.weight z*μ.weight w| ≤ (1/16)*μ.weight z)
    (g : V → ℝ) (hg : μ.expect g=0) :
    ∑ z, ∑ w, P z w * (g z*g w) ≤ (1/16) * (nrm μ g)^2 := by
  let E z w := P z w - μ.weight z*μ.weight w
  have es (z w) : E z w = E w z := by dsimp only [E]; rw [symm z w,mul_comm]
  have ident : ∑ z, ∑ w, E z w * (g z*g w) = ∑ z, ∑ w, P z w * (g z*g w) := by
    have h (z w) : E z w * (g z*g w) = P z w*(g z*g w)-(μ.weight z*g z)*(μ.weight w*g w) := by dsimp [E];ring
    simp only [h,sum_sub_distrib,←mul_sum,show (∑ w, μ.weight w*g w)=0 from hg,mul_zero,sub_zero]
  have left : ∑ z, ∑ w, |E z w| *g z^2 ≤ (1/16)*(nrm μ g)^2 := by
    rw [square_energy,mul_sum]
    exact sum_le_sum fun z _ => by rw [←sum_mul]; nlinarith only [mul_le_mul_of_nonneg_right (row z) (sq_nonneg (g z))]
  have right : ∑ z, ∑ w, |E z w| *g w^2 = ∑ z, ∑ w, |E z w| *g z^2 := by
    rw [sum_comm]; exact sum_congr rfl fun z _ => sum_congr rfl fun w _ => by rw [es w z]
  have bound (z w) : 2 * (E z w*(g z*g w)) ≤ |E z w| *g z^2 + |E z w| *g w^2 := by
    by_cases s : 0 ≤ E z w
    · rw [abs_of_nonneg s]
      nlinarith only [mul_nonneg s (sq_nonneg (g z-g w))]
    · rw [abs_of_neg (lt_of_not_ge s)]
      nlinarith only [mul_nonneg (neg_nonneg.mpr (le_of_not_ge s)) (sq_nonneg (g z+g w))]
  have all := sum_le_sum (s := univ) fun z _ => sum_le_sum (s := univ) fun w _ => bound z w
  simp only [←mul_sum,sum_add_distrib] at all
  rw [right,ident] at all
  linarith

/-- It suffices to minorize the two-step joint law on the good pairs. The
stationary exceptional mass can depend on the first half. -/
theorem contraction_of_minorization (ν : FiniteLaw (X × Y)) (bad : SY ν → SY ν → Prop) [DecidableRel bad]
    (small : ∀ z, (∑ w, if bad z w then (resY ν).weight w else 0) ≤ 1/64)
    (minor : ∀ z w, ¬bad z w → 63/64*(resY ν).weight z*(resY ν).weight w ≤ twoStep ν z w)
    (g : SY ν → ℝ) (hg : (resY ν).expect g=0) :
    nrm (resX ν) (condA ν g) ≤ (1/4)*nrm (resY ν) g := by
  have sq := centered_energy_bound (resY ν) _ (step_symm ν)
    (absolute_row (resY ν) _ (step_nonneg ν) (step_row ν) bad small minor) g hg
  rw [step_form] at sq
  have r := Real.sqrt_nonneg (ip (resY ν) g g)
  change 0 ≤ nrm (resY ν) g at r
  nlinarith only [sq,r]

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
