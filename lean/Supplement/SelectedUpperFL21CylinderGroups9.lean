module

public import Supplement.SelectedUpperFL21Cylinders

/-! Kernel checks of the indicated first-edge groups in the FL21 certificate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber.FL21

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem group81 : GroupSound (81 : Idx) := by decide +kernel
theorem group82 : GroupSound (82 : Idx) := by decide +kernel
theorem group83 : GroupSound (83 : Idx) := by decide +kernel
theorem group84 : GroupSound (84 : Idx) := by decide +kernel
theorem group85 : GroupSound (85 : Idx) := by decide +kernel
theorem group86 : GroupSound (86 : Idx) := by decide +kernel
theorem group87 : GroupSound (87 : Idx) := by decide +kernel
theorem group88 : GroupSound (88 : Idx) := by decide +kernel
theorem group89 : GroupSound (89 : Idx) := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber.FL21
