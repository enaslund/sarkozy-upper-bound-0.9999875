module

public import Supplement.SelectedUpperFLCylinders

/-! The 4,374 verified rows account for all but 841 of the 84-edge masks.
Twice the total unscaled price, including complete rectangles, is at most 1,900,000. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.FL.Certificate

open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem number_of_rows : Fintype.card Row = 4374 := by decide +kernel
theorem mass : ∑ i : Row, 2^(countAlive (data i)) = 2^84-841 := by decide +kernel
theorem price : ∑ i : Row, mult (data i)*(data i).twicePrice ≤ 1900000 := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.FL.Certificate
