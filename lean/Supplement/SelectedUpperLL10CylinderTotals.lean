module

public import Supplement.SelectedUpperLL10Cylinders

/-! The 6,048 verified rows account for all but 1405 of the 96-edge masks.
Twice the total unscaled price, including complete rectangles, is at most 4,900,000. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.LL10.Certificate

open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem number_of_rows : Fintype.card Row = 6048 := by decide +kernel
theorem mass : ∑ i : Row, 2^(countAlive (data i)) = 2^96-1405 := by decide +kernel
theorem price : ∑ i : Row, mult (data i)*(data i).twicePrice ≤ 4900000 := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.LL10.Certificate
