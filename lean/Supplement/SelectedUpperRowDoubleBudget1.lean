module

public import Supplement.SelectedUpperRowDoubleClasses

/-! Kernel replay of the compressed ordinary six-by-six row budgets. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE.Classes

open Finset
set_option maxRecDepth 90000
set_option maxHeartbeats 0

theorem sum_12 : (∑ R∈lists (1,2), budget R) = 162090 := by decide +kernel
theorem sum_13 : (∑ R∈lists (1,3), budget R) = 66130 := by decide +kernel
theorem sum_14 : (∑ R∈lists (1,4), budget R) = 27490 := by decide +kernel
theorem sum_15 : (∑ R∈lists (1,5), budget R) = 0 := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE.Classes
