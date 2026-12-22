module

public import Supplement.SelectedUpperRowDoubleClasses

/-! Kernel replay of the compressed ordinary six-by-six row budgets. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE.Classes

open Finset
set_option maxRecDepth 90000
set_option maxHeartbeats 0

theorem sum_50 : (∑ R∈lists (5,0), budget R) = 160410 := by decide +kernel
theorem sum_51 : (∑ R∈lists (5,1), budget R) = 88450 := by decide +kernel
theorem sum_52 : (∑ R∈lists (5,2), budget R) = 40395 := by decide +kernel
theorem sum_53 : (∑ R∈lists (5,3), budget R) = 17490 := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE.Classes
