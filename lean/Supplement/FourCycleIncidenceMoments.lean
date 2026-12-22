module

public import Supplement.FourCycleIncidenceEval

/-! Character moments of three or four evaluations of a binary quadratic.
The fourth moment uses the elementary two-root character identity. -/
@[expose] public section

namespace Sarkozy.DLK.Incidence

open Finset Sarkozy.Target

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

variable {p : ℕ} [Fact p.Prime]

local notation "χ" => quadraticChar (ZMod p)

theorem chi_sum (hp : p ≠ 2) : ∑ t, χ t = 0 :=
  quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; exact hp)

theorem chi_squared_sum (hp : p ≠ 2) : ∑ t, (χ t)^2 = (p:ℤ)-1 := by
  simpa [sq,ZMod.card] using
    Sarkozy.TraceMixing.sum_chi_mul_chi (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp) 0 0

private theorem last_sum (hp : p ≠ 2) (x y : ZMod p) :
    ∑ z, χ z * χ (x+y+z) = (if y = -x then (p:ℤ) else 0)-1 := by
  have h : 0 = -(x+y) ↔ y = -x := by constructor <;> intro e <;> linear_combination e
  simpa only [sub_zero,sub_neg_eq_add,add_comm _ (x+y),h,ZMod.card] using
    Sarkozy.TraceMixing.sum_chi_mul_chi (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp) 0 (-(x+y))

theorem triple_moment (hp : p ≠ 2) :
    (∑ x, ∑ y, ∑ z, χ x * χ y * χ z * χ (x+y+z)) = χ (-1) * (p:ℤ) * (p-1) := by
  have inner (x : ZMod p) :
      (∑ y, ∑ z, χ x * χ y * χ z * χ (x+y+z)) = χ x * χ (-x) * (p:ℤ) := by
    calc
      _ = ∑ y, (χ x * χ y) * ((if y = -x then (p:ℤ) else 0)-1) := by
        apply sum_congr rfl; intro y _
        rw [←last_sum hp, mul_sum]
        apply sum_congr rfl; intro z _; ring
      _ = χ x * χ (-x) * (p:ℤ) := by
        simp only [mul_sub,mul_ite,mul_zero,mul_one,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,←mul_sum,chi_sum hp,sub_zero]
  simp_rw [inner]
  have flip (x : ZMod p) : χ x * χ (-x) * (p:ℤ) = (χ (-1)*(p:ℤ))*(χ x)^2 := by
    rw [← neg_one_mul x,map_mul]
    ring
  simp_rw [flip]
  rw [←mul_sum,chi_squared_sum hp]

/-- Scaling each of the three independent evaluations contributes one
character of the product of the three coefficients. -/
theorem scaled_moment (hp : p ≠ 2) {A B C : ZMod p} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (sign : χ (-A*B*C) = 1) :
    (∑ x, ∑ y, ∑ z, χ x * χ y * χ z * χ (A*x+B*y+C*z)) = (p:ℤ)*(p-1) := by
  let F (x y z : ZMod p) := χ x * χ y * χ z * χ (x+y+z)
  have rescale {a : ZMod p} (h : a ≠ 0) (x : ZMod p) : χ a * χ (a*x) = χ x := by
    rw [map_mul,←mul_assoc,←sq,quadraticChar_sq_one h,one_mul]
  have point (x y z : ZMod p) :
      χ x * χ y * χ z * χ (A*x+B*y+C*z) = χ (A*B*C) * F (A*x) (B*y) (C*z) := by
    nth_rw 1 [←rescale hA x,←rescale hB y,←rescale hC z]
    simp only [F,map_mul]; ring
  have changeSum : (∑ x, ∑ y, ∑ z, F (A*x) (B*y) (C*z)) = ∑ x, ∑ y, ∑ z, F x y z := by
    have one (a : ZMod p) (ha : a ≠ 0) (f : ZMod p → ℤ) :
        (∑ i, f (a*i)) = ∑ i, f i := (mulLeft_bijective₀ a ha).sum_comp f
    calc
      _ = ∑ x, ∑ y, ∑ z, F (A*x) (B*y) z := sum_congr rfl fun x _ => sum_congr rfl fun y _ => one C hC _
      _ = ∑ x, ∑ y, ∑ z, F (A*x) y z := sum_congr rfl fun x _ => one B hB (fun y => ∑ z, F (A*x) y z)
      _ = _ := one A hA (fun x => ∑ y, ∑ z, F x y z)
  simp_rw [point,←mul_sum]
  rw [changeSum]
  change χ (A*B*C) * (∑ x, ∑ y, ∑ z, χ x * χ y * χ z * χ (x+y+z)) = _
  rw [triple_moment hp]
  have sg : χ (A*B*C)*χ (-1) = 1 := by
    rw [←map_mul,show (A*B*C)*(-1) = -A*B*C by ring,sign]
  linear_combination (p:ℤ)*(p-1)*sg

theorem disjoint_moment (hp : p ≠ 2) {a b c d : Point p}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d) :
    (∑ q : Quad p, χ (value q a) * χ (value q b) * χ (value q c) * χ (value q d)) = (p:ℤ)*(p-1) := by
  let A := coordinate a b c d
  let B := coordinate b a c d
  let C := coordinate c a b d
  let F (v : Quad p) := χ v.1 * χ v.2.1 * χ v.2.2 * χ (A*v.1+B*v.2.1+C*v.2.2)
  obtain ⟨u,hu,prod⟩ := coordinate_square ab ac bc ad bd cd
  have nz : -A*B*C ≠ 0 := by change -coordinate a b c d * _ * _ ≠ 0; rw [prod]; exact pow_ne_zero _ hu
  have abc := mul_ne_zero_iff.mp nz
  have hab := mul_ne_zero_iff.mp abc.1
  have sgn : χ (-A*B*C) = 1 := by rw [show -A*B*C = u^2 from prod,quadraticChar_sq_one' hu]
  calc
    _ = ∑ q, F (evalEquiv ab ac bc q) := by
      apply sum_congr rfl; intro q _
      rw [value_of_three ab ac bc d]
      rfl
    _ = ∑ v, F v := (evalEquiv ab ac bc).sum_comp F
    _ = _ := by
      simp only [Fintype.sum_prod_type,F]
      exact scaled_moment hp (neg_ne_zero.mp hab.1) hab.2 abc.2 sgn

end Sarkozy.DLK.Incidence
