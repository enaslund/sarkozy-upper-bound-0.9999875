module

public import Supplement.SelectedUpperLL10Cylinders

/-! Kernel checks of the indicated first-edge groups in the LL10 certificate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.LL10.Certificate

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem group90 : GroupSound (90 : Idx) := by decide +kernel
theorem group91 : GroupSound (91 : Idx) := by decide +kernel
theorem group92 : GroupSound (92 : Idx) := by decide +kernel
theorem group93 : GroupSound (93 : Idx) := by decide +kernel
theorem group94 : GroupSound (94 : Idx) := by decide +kernel
theorem group95 : GroupSound (95 : Idx) := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.LL10.Certificate
