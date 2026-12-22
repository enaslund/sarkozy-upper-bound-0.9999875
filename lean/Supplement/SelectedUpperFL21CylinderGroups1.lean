module

public import Supplement.SelectedUpperFL21Cylinders

/-! Kernel checks of the indicated first-edge groups in the FL21 certificate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber.FL21

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem group09 : GroupSound (9 : Idx) := by decide +kernel
theorem group10 : GroupSound (10 : Idx) := by decide +kernel
theorem group11 : GroupSound (11 : Idx) := by decide +kernel
theorem group12 : GroupSound (12 : Idx) := by decide +kernel
theorem group13 : GroupSound (13 : Idx) := by decide +kernel
theorem group14 : GroupSound (14 : Idx) := by decide +kernel
theorem group15 : GroupSound (15 : Idx) := by decide +kernel
theorem group16 : GroupSound (16 : Idx) := by decide +kernel
theorem group17 : GroupSound (17 : Idx) := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber.FL21
