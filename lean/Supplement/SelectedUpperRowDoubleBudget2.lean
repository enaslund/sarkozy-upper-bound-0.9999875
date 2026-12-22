module

public import Supplement.SelectedUpperRowDoubleClasses

/-! Kernel replay of the compressed ordinary six-by-six row budgets. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE.Classes

open Finset
set_option maxRecDepth 90000
set_option maxHeartbeats 0

theorem sum_20 : (∑ R∈lists (2,0), budget R) = 590190 := by decide +kernel
theorem sum_21 : (∑ R∈lists (2,1), budget R) = 289330 := by decide +kernel
theorem sum_24 : (∑ R∈lists (2,4), budget R) = 15660 := by decide +kernel
theorem sum_25 : (∑ R∈lists (2,5), budget R) = 0 := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE.Classes
