module

public import Supplement.PhysicalUpperLineDenseELVisibleData

/-! Positive rational pivots for both full Hermitian signs on ELVisible. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.ELVisible
open Nine.Soft

set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

theorem tests : ∀ a sign : Bool,PSD.check (schurTable (leaves a) singleton (cap 2 true a) a sign)=true := by
  decide +kernel

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.ELVisible
