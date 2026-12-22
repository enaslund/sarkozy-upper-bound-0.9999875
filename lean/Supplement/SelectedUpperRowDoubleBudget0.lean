module

public import Supplement.SelectedUpperRowDoubleClasses

/-! Kernel replay of the compressed ordinary six-by-six row budgets. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE.Classes

open Finset
set_option maxRecDepth 90000
set_option maxHeartbeats 0

theorem sum_02 : (∑ R∈lists (0,2), budget R) = 310350 := by decide +kernel
theorem sum_03 : (∑ R∈lists (0,3), budget R) = 125600 := by decide +kernel
theorem sum_04 : (∑ R∈lists (0,4), budget R) = 48565 := by decide +kernel
theorem sum_05 : (∑ R∈lists (0,5), budget R) = 0 := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE.Classes
