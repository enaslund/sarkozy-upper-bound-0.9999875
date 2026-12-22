module

public import Supplement.SelectedUpperEL21Cylinders

/-! Kernel checks of the indicated first-edge groups in the EL21 certificate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber.EL21

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem group54 : GroupSound (54 : Idx) := by decide +kernel
theorem group55 : GroupSound (55 : Idx) := by decide +kernel
theorem group56 : GroupSound (56 : Idx) := by decide +kernel
theorem group57 : GroupSound (57 : Idx) := by decide +kernel
theorem group58 : GroupSound (58 : Idx) := by decide +kernel
theorem group59 : GroupSound (59 : Idx) := by decide +kernel
theorem group60 : GroupSound (60 : Idx) := by decide +kernel
theorem group61 : GroupSound (61 : Idx) := by decide +kernel
theorem group62 : GroupSound (62 : Idx) := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber.EL21
