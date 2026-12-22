module

public import Supplement.PhysicalUpperSoftNineStars

/-! The symmetric cap four for the old signed matrix in each nine-site geometry. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def zeroCoeffs : Coeff := fun _ _ => 0

theorem old_antisymmetric : ∀ (k : Fin 3) (i j : I), old k j i = -old k i j := by
  decide +kernel

theorem old_checks (k : Fin 3) (sign : Bool) : PSD.check (realTest zeroCoeffs (old k) 4 false sign)=true := by
  fin_cases k <;> cases sign <;> decide +kernel

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
