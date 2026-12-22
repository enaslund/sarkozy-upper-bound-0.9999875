module

public import Supplement.SelectedUpperRowDoubleClasses

/-! Kernel replay of the compressed ordinary six-by-six row budgets. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE.Classes

open Finset
set_option maxRecDepth 90000
set_option maxHeartbeats 0

theorem sum_30 : (∑ R∈lists (3,0), budget R) = 374800 := by decide +kernel
theorem sum_31 : (∑ R∈lists (3,1), budget R) = 192390 := by decide +kernel
theorem sum_34 : (∑ R∈lists (3,4), budget R) = 8830 := by decide +kernel
theorem sum_35 : (∑ R∈lists (3,5), budget R) = 0 := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE.Classes
