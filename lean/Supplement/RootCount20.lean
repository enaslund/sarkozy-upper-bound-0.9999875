module

public import Supplement.HistoricalKeys

/-! Count the accepted headers one starting column at a time to bound the
memory used by kernel reduction. The counts use the physical cross-edge mask. -/

@[expose] public section

namespace Sarkozy.HistoricalRoots
open Sarkozy.F3Kernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem col00 : columnCount LL20 0 = 5677 := by decide +kernel
private theorem col01 : columnCount LL20 1 = 5503 := by decide +kernel
private theorem col02 : columnCount LL20 2 = 5188 := by decide +kernel
private theorem col03 : columnCount LL20 3 = 5155 := by decide +kernel
private theorem col04 : columnCount LL20 4 = 4840 := by decide +kernel
private theorem col05 : columnCount LL20 5 = 4881 := by decide +kernel
private theorem col06 : columnCount LL20 6 = 4566 := by decide +kernel
private theorem col07 : columnCount LL20 7 = 4466 := by decide +kernel
private theorem col08 : columnCount LL20 8 = 5488 := by decide +kernel
private theorem col09 : columnCount LL20 9 = 5332 := by decide +kernel
private theorem col10 : columnCount LL20 10 = 5078 := by decide +kernel
private theorem col11 : columnCount LL20 11 = 4636 := by decide +kernel
private theorem col12 : columnCount LL20 12 = 3754 := by decide +kernel
private theorem col13 : columnCount LL20 13 = 4180 := by decide +kernel
private theorem col14 : columnCount LL20 14 = 3503 := by decide +kernel
private theorem col15 : columnCount LL20 15 = 4039 := by decide +kernel
private theorem col16 : columnCount LL20 16 = 3029 := by decide +kernel
private theorem col17 : columnCount LL20 17 = 2996 := by decide +kernel
private theorem col18 : columnCount LL20 18 = 3086 := by decide +kernel
private theorem col19 : columnCount LL20 19 = 2475 := by decide +kernel
private theorem col20 : columnCount LL20 20 = 2575 := by decide +kernel
private theorem col21 : columnCount LL20 21 = 2719 := by decide +kernel
private theorem col22 : columnCount LL20 22 = 2117 := by decide +kernel
private theorem col23 : columnCount LL20 23 = 1880 := by decide +kernel
private theorem col24 : columnCount LL20 24 = 1710 := by decide +kernel
private theorem col25 : columnCount LL20 25 = 2196 := by decide +kernel
private theorem col26 : columnCount LL20 26 = 1666 := by decide +kernel
private theorem col27 : columnCount LL20 27 = 1571 := by decide +kernel
private theorem col28 : columnCount LL20 28 = 1149 := by decide +kernel
private theorem col29 : columnCount LL20 29 = 1076 := by decide +kernel
private theorem col30 : columnCount LL20 30 = 922 := by decide +kernel
private theorem col31 : columnCount LL20 31 = 822 := by decide +kernel
private theorem col32 : columnCount LL20 32 = 433 := by decide +kernel
private theorem col33 : columnCount LL20 33 = 318 := by decide +kernel
private theorem col34 : columnCount LL20 34 = 174 := by decide +kernel
private theorem col35 : columnCount LL20 35 = 0 := by decide +kernel

private def counts : List ℕ :=
  [5677, 5503, 5188, 5155, 4840, 4881, 4566, 4466, 5488, 5332, 5078, 4636, 3754, 4180, 3503, 4039, 3029, 2996, 3086, 2475, 2575, 2719, 2117, 1880, 1710, 2196, 1666, 1571, 1149, 1076, 922, 822, 433, 318, 174, 0]

private theorem columnCounts (y : Fin 36) : columnCount LL20 y = counts.getD y 0 := by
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

theorem LL20_key_count : (keys LL20).length = 109200 := by
  have h : columnCount LL20 = (fun y : Fin 36 => counts.getD y.val 0) := funext columnCounts
  rw [keyCount_by_column, h]
  decide +kernel

end Sarkozy.HistoricalRoots
