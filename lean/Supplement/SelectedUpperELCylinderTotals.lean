module

public import Supplement.SelectedUpperELCylinders

/-! The 3,024 verified rows account for all but 469 of the 72-edge masks.
Twice the total unscaled price, including complete rectangles, is at most 612,000. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.EL.Certificate

open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem number_of_rows : Fintype.card Row = 3024 := by decide +kernel
theorem mass : ∑ i : Row, 2^(countAlive (data i)) = 2^72-469 := by decide +kernel
theorem price : ∑ i : Row, mult (data i)*(data i).twicePrice ≤ 612000 := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.EL.Certificate
