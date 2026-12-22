module

public import Supplement.SelectedUpperFL21Cylinders

/-! Kernel checks of the indicated first-edge groups in the FL21 certificate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber.FL21

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem group27 : GroupSound (27 : Idx) := by decide +kernel
theorem group28 : GroupSound (28 : Idx) := by decide +kernel
theorem group29 : GroupSound (29 : Idx) := by decide +kernel
theorem group30 : GroupSound (30 : Idx) := by decide +kernel
theorem group31 : GroupSound (31 : Idx) := by decide +kernel
theorem group32 : GroupSound (32 : Idx) := by decide +kernel
theorem group33 : GroupSound (33 : Idx) := by decide +kernel
theorem group34 : GroupSound (34 : Idx) := by decide +kernel
theorem group35 : GroupSound (35 : Idx) := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber.FL21
