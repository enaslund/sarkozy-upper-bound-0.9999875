module

public import Supplement.SelectedUpperRowDoubleClasses

/-! Kernel replay of the compressed ordinary six-by-six row budgets. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE.Classes

open Finset
set_option maxRecDepth 90000
set_option maxHeartbeats 0

theorem sum_40 : (∑ R∈lists (4,0), budget R) = 250445 := by decide +kernel
theorem sum_41 : (∑ R∈lists (4,1), budget R) = 134920 := by decide +kernel
theorem sum_42 : (∑ R∈lists (4,2), budget R) = 60300 := by decide +kernel
theorem sum_43 : (∑ R∈lists (4,3), budget R) = 24735 := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE.Classes
