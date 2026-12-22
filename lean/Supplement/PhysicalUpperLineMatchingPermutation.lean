module

public import Supplement.PhysicalUpperLineMatchingTensor

/-! Reindex the six observed target coordinates by the query rotation. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.ConstantLine
variable {p : ℕ}

def rot : Equiv.Perm (ZMod 6) where
  toFun := chamberRotation
  invFun j := chamberRotation (chamberRotation j)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def rotTuple (p : ℕ) : Equiv.Perm (Y p) where
  toFun x j := x (rot.symm j)
  invFun x j := x (rot j)
  left_inv x := funext fun j=>congrArg x (rot.symm_apply_apply j)
  right_inv x := funext fun j=>congrArg x (rot.apply_symm_apply j)

theorem rot_three (x : Y p) : rotTuple p (rotTuple p (rotTuple p x))=x :=
  funext fun j=>congrArg x ((by decide +kernel : ∀ i,rot.symm (rot.symm (rot.symm i))=i) j)

end Sarkozy.RecordInduction.UpperRepair.ConstantLine
