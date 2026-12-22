module

public import Supplement.SelectedUpperFLCylinders

/-! Kernel checks of the indicated first-edge groups in the FL22 certificate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.FL.Certificate

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem group81 : GroupSound (81 : Idx) := by decide +kernel
theorem group82 : GroupSound (82 : Idx) := by decide +kernel
theorem group83 : GroupSound (83 : Idx) := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.FL.Certificate
