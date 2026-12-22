module

public import Supplement.SelectedUpperEL21Cylinders

/-! Kernel checks of the indicated first-edge groups in the EL21 certificate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber.EL21

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem group45 : GroupSound (45 : Idx) := by decide +kernel
theorem group46 : GroupSound (46 : Idx) := by decide +kernel
theorem group47 : GroupSound (47 : Idx) := by decide +kernel
theorem group48 : GroupSound (48 : Idx) := by decide +kernel
theorem group49 : GroupSound (49 : Idx) := by decide +kernel
theorem group50 : GroupSound (50 : Idx) := by decide +kernel
theorem group51 : GroupSound (51 : Idx) := by decide +kernel
theorem group52 : GroupSound (52 : Idx) := by decide +kernel
theorem group53 : GroupSound (53 : Idx) := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber.EL21
