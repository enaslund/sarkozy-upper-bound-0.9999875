module

public import Sarkozy.UpperCapsPaper.StarPivotRows
public import Sarkozy.UpperCapsPaper.StarPivotOrders
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-! # Reconstruct both root cuts' norm and mean groups from their signed matrices -/
@[expose] public section

namespace Sarkozy.UpperCapsPaper.StarPivot

open Sarkozy.SpectralD.Root

set_option maxHeartbeats 4000000 in
theorem LL20_normRows_agree : rowsAgree LL20_sigTable LL20_normOrder LL20_normRows := by
  unfold rowsAgree
  constructor
  · decide +kernel
  · intro k
    fin_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem LL20_meanRows_agree : rowsAgree LL20_sigTable (meanOrder LL20_sigTable) LL20_meanRows := by
  unfold rowsAgree
  constructor
  · decide +kernel
  · intro k
    fin_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem LL22_normRows_agree : rowsAgree LL22_sigTable LL22_normOrder LL22_normRows := by
  unfold rowsAgree
  constructor
  · decide +kernel
  · intro k
    fin_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem LL22_meanRows_agree : rowsAgree LL22_sigTable (meanOrder LL22_sigTable) LL22_meanRows := by
  unfold rowsAgree
  constructor
  · decide +kernel
  · intro k
    fin_cases k <;> decide +kernel

end Sarkozy.UpperCapsPaper.StarPivot
