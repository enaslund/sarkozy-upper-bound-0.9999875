module

public import Supplement.PhysicalUpperSoftNineFrameTable

/-! Exhaustive physical Gram row sums in the SD state. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Frame
open Sarkozy.UpperComparison
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem rowsSD (φ : Pat (st 2)) : upperFate (ordinary (st 2) φ)=.changed →
    ∀ a : I ⊕ dictionary (old 2) (new φ),
      rowTenth 2 (dictionary (old 2) (new φ)) a ≤ 10*frameSlope 2 := by
  rcases φ with ⟨i,j⟩
  change Fin 2 at i
  change Fin 3 at j
  fin_cases i
  · fin_cases j
    · intro _
      decide +kernel
    · intro _
      decide +kernel
    · intro _
      decide +kernel
  · fin_cases j
    · intro _
      decide +kernel
    · intro _
      decide +kernel
    · intro _
      decide +kernel

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Frame
