module

public import Supplement.PhysicalUpperLineDenseMixtureIIVisibleData

/-! Positive rational pivots for both full Hermitian signs on MixtureIIVisible. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.MixtureIIVisible
open Nine.Soft

set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

theorem tests : ∀ a sign : Bool,PSD.check (schurTable (leaves a) singleton (cap 1 true a) a sign)=true := by
  decide +kernel

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.MixtureIIVisible
