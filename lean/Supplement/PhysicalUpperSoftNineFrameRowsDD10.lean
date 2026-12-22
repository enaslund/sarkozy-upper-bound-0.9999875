module

public import Supplement.PhysicalUpperSoftNineFrameTable

/-! Row-sum certificate on the DD (1,0) common dictionary. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Frame.DD10
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
abbrev D := dictionary (old 0) (new (k:=0) ((1:Fin 3),(0:Fin 3)))

theorem rows : ∀ a : I ⊕ D, rowTenth 0 D a ≤ 10*frameSlope 0 := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Frame.DD10
