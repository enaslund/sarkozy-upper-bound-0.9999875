module

public import Supplement.SelectedMiddleL20CorePinLower

/-! The twenty-six negative uniform chamber rows after accounting for
multiple collisions and all four full-to-constant private pins. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot
open Sarkozy.PartV

/-- The remaining uniform estimates concern the sixteen full core pins
and four constant private pins. All collision prices in these conditions
are explicit functions of the prime and the exact physical avoidance
probability. -/
structure ChamberCorePinTiltedEstimates : Prop where
  uniform : ∀ (i : Fin 33) (p : ℕ) [Fact p.Prime], i.val < 26 → p%4=3 → pieceStart i ≤ p → p < pieceStop i → L20.CorePinLower i p
  tilted : ∀ (i : Fin 33) (p : ℕ) [Fact p.Prime], 26 ≤ i.val → p%4=3 → pieceStart i ≤ p → p < pieceStop i → AtPrime i .chamber p
  coherent : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart 32 ≤ p → p < pieceStop 32 → AtPrime 32 .layer p

theorem chamberLowerTiltedEstimates_of_corePins (h : ChamberCorePinTiltedEstimates) : ChamberLowerTiltedEstimates where
  uniform i p _ hi h3 hp hs := L20.lower_of_corePins i hi hp h3 (h.uniform i p hi h3 hp hs)
  tilted := h.tilted
  coherent := h.coherent

end Sarkozy.RecordInduction.MiddleRoot
