module

public import Supplement.FourCycleActionOrbit

/-! The reciprocal change of parameter in the odd-degree family is a
projective linear automorphism. Its pole and its value at infinity account
for the two boundary points in the geometric pullback. -/
@[expose] public section

namespace Sarkozy.DLK
open Sarkozy.Target
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def reciprocalMatrix (a : K) : PlaneAut p := columnFrame (0,1) (1,-a) (by simp [wedge])

theorem reciprocal_pole (a : K) : projectiveLinearAction p (reciprocalMatrix a) (some a) = none := by
  simp [reciprocalMatrix,projectiveLinearAction,linearPoint,projRep,columnFrame,linePoint,smul_eq_mul]

theorem reciprocal_infty (a : K) : projectiveLinearAction p (reciprocalMatrix a) none = some 0 := by
  simp [reciprocalMatrix,projectiveLinearAction,linearPoint,projRep,columnFrame,linePoint,smul_eq_mul]

theorem reciprocal_finite {a x : K} (h : x ≠ a) :
    projectiveLinearAction p (reciprocalMatrix a) (some x) = some (x-a)⁻¹ := by
  simp [reciprocalMatrix,projectiveLinearAction,linearPoint,projRep,columnFrame,linePoint,smul_eq_mul,
    ← sub_eq_add_neg,sub_ne_zero.mpr h,one_div]

end Sarkozy.DLK
