module

public import Supplement.HistoricalKeys

/-! Count the accepted headers one starting column at a time to bound the
memory used by kernel reduction. The counts use the physical cross-edge mask. -/

@[expose] public section

namespace Sarkozy.HistoricalRoots
open Sarkozy.F3Kernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem col00 : columnCount LL22 0 = 5138 := by decide +kernel
private theorem col01 : columnCount LL22 1 = 5021 := by decide +kernel
private theorem col02 : columnCount LL22 2 = 4847 := by decide +kernel
private theorem col03 : columnCount LL22 3 = 4583 := by decide +kernel
private theorem col04 : columnCount LL22 4 = 4519 := by decide +kernel
private theorem col05 : columnCount LL22 5 = 4480 := by decide +kernel
private theorem col06 : columnCount LL22 6 = 4304 := by decide +kernel
private theorem col07 : columnCount LL22 7 = 4169 := by decide +kernel
private theorem col08 : columnCount LL22 8 = 3923 := by decide +kernel
private theorem col09 : columnCount LL22 9 = 3825 := by decide +kernel
private theorem col10 : columnCount LL22 10 = 3690 := by decide +kernel
private theorem col11 : columnCount LL22 11 = 3533 := by decide +kernel
private theorem col12 : columnCount LL22 12 = 3269 := by decide +kernel
private theorem col13 : columnCount LL22 13 = 3247 := by decide +kernel
private theorem col14 : columnCount LL22 14 = 3106 := by decide +kernel
private theorem col15 : columnCount LL22 15 = 2992 := by decide +kernel
private theorem col16 : columnCount LL22 16 = 2726 := by decide +kernel
private theorem col17 : columnCount LL22 17 = 2648 := by decide +kernel
private theorem col18 : columnCount LL22 18 = 2455 := by decide +kernel
private theorem col19 : columnCount LL22 19 = 2374 := by decide +kernel
private theorem col20 : columnCount LL22 20 = 2238 := by decide +kernel
private theorem col21 : columnCount LL22 21 = 2124 := by decide +kernel
private theorem col22 : columnCount LL22 22 = 1945 := by decide +kernel
private theorem col23 : columnCount LL22 23 = 1723 := by decide +kernel
private theorem col24 : columnCount LL22 24 = 1565 := by decide +kernel
private theorem col25 : columnCount LL22 25 = 1491 := by decide +kernel
private theorem col26 : columnCount LL22 26 = 1255 := by decide +kernel
private theorem col27 : columnCount LL22 27 = 1141 := by decide +kernel
private theorem col28 : columnCount LL22 28 = 987 := by decide +kernel
private theorem col29 : columnCount LL22 29 = 981 := by decide +kernel
private theorem col30 : columnCount LL22 30 = 699 := by decide +kernel
private theorem col31 : columnCount LL22 31 = 600 := by decide +kernel
private theorem col32 : columnCount LL22 32 = 388 := by decide +kernel
private theorem col33 : columnCount LL22 33 = 234 := by decide +kernel
private theorem col34 : columnCount LL22 34 = 264 := by decide +kernel
private theorem col35 : columnCount LL22 35 = 0 := by decide +kernel

private def counts : List ℕ :=
  [5138, 5021, 4847, 4583, 4519, 4480, 4304, 4169, 3923, 3825, 3690, 3533, 3269, 3247, 3106, 2992, 2726, 2648, 2455, 2374, 2238, 2124, 1945, 1723, 1565, 1491, 1255, 1141, 987, 981, 699, 600, 388, 234, 264, 0]

private theorem columnCounts (y : Fin 36) : columnCount LL22 y = counts.getD y 0 := by
  fin_cases y
  · exact col00
  · exact col01
  · exact col02
  · exact col03
  · exact col04
  · exact col05
  · exact col06
  · exact col07
  · exact col08
  · exact col09
  · exact col10
  · exact col11
  · exact col12
  · exact col13
  · exact col14
  · exact col15
  · exact col16
  · exact col17
  · exact col18
  · exact col19
  · exact col20
  · exact col21
  · exact col22
  · exact col23
  · exact col24
  · exact col25
  · exact col26
  · exact col27
  · exact col28
  · exact col29
  · exact col30
  · exact col31
  · exact col32
  · exact col33
  · exact col34
  · exact col35

theorem LL22_key_count : (keys LL22).length = 92484 := by
  have h : columnCount LL22 = (fun y : Fin 36 => counts.getD y.val 0) := funext columnCounts
  rw [keyCount_by_column, h]
  decide +kernel

end Sarkozy.HistoricalRoots
