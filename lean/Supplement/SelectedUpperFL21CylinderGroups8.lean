module

public import Supplement.SelectedUpperFL21Cylinders

/-! Kernel checks of the indicated first-edge groups in the FL21 certificate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber.FL21

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem group72 : GroupSound (72 : Idx) := by decide +kernel
theorem group73 : GroupSound (73 : Idx) := by decide +kernel
theorem group74 : GroupSound (74 : Idx) := by decide +kernel
theorem group75 : GroupSound (75 : Idx) := by decide +kernel
theorem group76 : GroupSound (76 : Idx) := by decide +kernel
theorem group77 : GroupSound (77 : Idx) := by decide +kernel
theorem group78 : GroupSound (78 : Idx) := by decide +kernel
theorem group79 : GroupSound (79 : Idx) := by decide +kernel
theorem group80 : GroupSound (80 : Idx) := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber.FL21
