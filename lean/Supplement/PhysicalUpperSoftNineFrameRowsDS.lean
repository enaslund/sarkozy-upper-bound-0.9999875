module

public import Supplement.PhysicalUpperSoftNineFrameTable

/-! Exhaustive physical Gram row sums in the DS state. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Frame
open Sarkozy.UpperComparison
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem rowsDS (φ : Pat (st 1)) : upperFate (ordinary (st 1) φ)=.changed →
    ∀ a : I ⊕ dictionary (old 1) (new φ),
      rowTenth 1 (dictionary (old 1) (new φ)) a ≤ 10*frameSlope 1 := by
  rcases φ with ⟨i,j⟩
  change Fin 3 at i
  change Fin 2 at j
  fin_cases i
  · fin_cases j
    · intro hc
      exfalso
      revert hc
      decide +kernel
    · intro hc
      exfalso
      revert hc
      decide +kernel
  · fin_cases j
    · intro _
      decide +kernel
    · intro _
      decide +kernel
  · fin_cases j
    · intro _
      decide +kernel
    · intro _
      decide +kernel

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Frame
