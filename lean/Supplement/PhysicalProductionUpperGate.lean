module

public import Supplement.UpperScaleRecords

/-! A deletion-only lower bound for the good mass of the 310 upper packets. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Sarkozy.PartV

set_option maxHeartbeats 4000000 in
/-- A single folded LR record pays the constant-label weight on every
selected band, including the 301 bands with rescaled completion weights. -/
theorem upper_folded_LR_gate : ∀ k : Fin 310,
    4 * ((UpperScale.record k).w .C .C + (UpperScale.record k).v .C .C) * 10^12 ≤
      (UpperScale.record k).v .L .R * (Nat.sqrt (UpperScale.base k).start : ℚ)^3 := by
  decide +kernel

end Sarkozy.RecordInduction.Production
