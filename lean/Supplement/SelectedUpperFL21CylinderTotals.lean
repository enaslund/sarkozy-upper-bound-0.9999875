module

public import Supplement.SelectedUpperFL21Cylinders

/-! The 6,360 verified rows account for all but 2173 of the 96-edge masks.
Twice the total unscaled price, including complete rectangles, is at most 5,700,000. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber.FL21

open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem number_of_rows : Fintype.card Row = 6360 := by decide +kernel
theorem mass : ∑ i : Row, 2^(countAlive (data i)) = 2^96-2173 := by decide +kernel
theorem price : ∑ i : Row, mult (data i)*(data i).twicePrice ≤ 5700000 := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber.FL21
