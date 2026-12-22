module

public import Supplement.PhysicalUpperSoftNineFrameTable
public import Supplement.PhysicalUpperSoftNineFrameRowsDD10

/-! Exhaustive physical Gram row sums in the DD state. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Frame
open Sarkozy.UpperComparison
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem rowsDD (φ : Pat (st 0)) : upperFate (ordinary (st 0) φ)=.changed →
    ∀ a : I ⊕ dictionary (old 0) (new φ),
      rowTenth 0 (dictionary (old 0) (new φ)) a ≤ 10*frameSlope 0 := by
  rcases φ with ⟨i,j⟩
  change Fin 3 at i
  change Fin 3 at j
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
    · intro hc
      exfalso
      revert hc
      decide +kernel
  · fin_cases j
    · exact fun _ => DD10.rows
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
