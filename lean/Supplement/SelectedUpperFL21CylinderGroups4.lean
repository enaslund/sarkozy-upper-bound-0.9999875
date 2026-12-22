module

public import Supplement.SelectedUpperFL21Cylinders

/-! Kernel checks of the indicated first-edge groups in the FL21 certificate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber.FL21

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem group36 : GroupSound (36 : Idx) := by decide +kernel
theorem group37 : GroupSound (37 : Idx) := by decide +kernel
theorem group38 : GroupSound (38 : Idx) := by decide +kernel
theorem group39 : GroupSound (39 : Idx) := by decide +kernel
theorem group40 : GroupSound (40 : Idx) := by decide +kernel
theorem group41 : GroupSound (41 : Idx) := by decide +kernel
theorem group42 : GroupSound (42 : Idx) := by decide +kernel
theorem group43 : GroupSound (43 : Idx) := by decide +kernel
theorem group44 : GroupSound (44 : Idx) := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber.FL21
