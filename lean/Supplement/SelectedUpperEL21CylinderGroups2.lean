module

public import Supplement.SelectedUpperEL21Cylinders

/-! Kernel checks of the indicated first-edge groups in the EL21 certificate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber.EL21

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem group18 : GroupSound (18 : Idx) := by decide +kernel
theorem group19 : GroupSound (19 : Idx) := by decide +kernel
theorem group20 : GroupSound (20 : Idx) := by decide +kernel
theorem group21 : GroupSound (21 : Idx) := by decide +kernel
theorem group22 : GroupSound (22 : Idx) := by decide +kernel
theorem group23 : GroupSound (23 : Idx) := by decide +kernel
theorem group24 : GroupSound (24 : Idx) := by decide +kernel
theorem group25 : GroupSound (25 : Idx) := by decide +kernel
theorem group26 : GroupSound (26 : Idx) := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber.EL21
