module

public import Supplement.SelectedUpperFL21Cylinders

/-! Kernel checks of the indicated first-edge groups in the FL21 certificate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber.FL21

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem group63 : GroupSound (63 : Idx) := by decide +kernel
theorem group64 : GroupSound (64 : Idx) := by decide +kernel
theorem group65 : GroupSound (65 : Idx) := by decide +kernel
theorem group66 : GroupSound (66 : Idx) := by decide +kernel
theorem group67 : GroupSound (67 : Idx) := by decide +kernel
theorem group68 : GroupSound (68 : Idx) := by decide +kernel
theorem group69 : GroupSound (69 : Idx) := by decide +kernel
theorem group70 : GroupSound (70 : Idx) := by decide +kernel
theorem group71 : GroupSound (71 : Idx) := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber.FL21
