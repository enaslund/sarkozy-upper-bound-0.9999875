module

public import Supplement.SelectedUpperEL21Cylinders

/-! Kernel checks of the indicated first-edge groups in the EL21 certificate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber.EL21

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem group00 : GroupSound (0 : Idx) := by decide +kernel
theorem group01 : GroupSound (1 : Idx) := by decide +kernel
theorem group02 : GroupSound (2 : Idx) := by decide +kernel
theorem group03 : GroupSound (3 : Idx) := by decide +kernel
theorem group04 : GroupSound (4 : Idx) := by decide +kernel
theorem group05 : GroupSound (5 : Idx) := by decide +kernel
theorem group06 : GroupSound (6 : Idx) := by decide +kernel
theorem group07 : GroupSound (7 : Idx) := by decide +kernel
theorem group08 : GroupSound (8 : Idx) := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber.EL21
