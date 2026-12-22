module

public import Supplement.PhysicalUpperSoftNineTree

/-! The disjoint two-witness tree and exact rational price for the DSOld channel. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Grouped.DSOld
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

def part0 : Tree :=
  (.fork (0, 7) (.fork (6, 1) (.fork (1, 6) .star (.fork (2, 7) .star (.leaf (1, 6) (2, 7) 1600))) (.fork (1, 6) (.fork (2, 7) .star (.leaf (6, 1) (2, 7) 1132)) (.leaf (6, 1) (1, 6) 800))) (.fork (6, 1) (.fork (1, 6) .star (.leaf (0, 7) (1, 6) 2263)) (.leaf (0, 7) (6, 1) 2263)))

def part1 : Tree :=
  (.fork (0, 7) (.fork (6, 1) (.fork (1, 6) (.fork (2, 7) .star (.leaf (0, 8) (2, 7) 1600)) (.leaf (0, 8) (1, 6) 1600)) (.leaf (0, 8) (6, 1) 1132)) (.fork (6, 1) (.fork (1, 6) (.fork (2, 7) .star (.leaf (0, 8) (2, 7) 1600)) (.leaf (0, 8) (1, 6) 1600)) (.leaf (0, 8) (6, 1) 1132)))

def part2 : Tree :=
  (.fork (7, 2) (.fork (0, 8) part0 part1) (.fork (0, 8) (.fork (0, 7) (.fork (6, 1) (.fork (1, 6) (.fork (2, 7) .star (.leaf (7, 2) (2, 7) 800)) (.leaf (7, 2) (1, 6) 1132)) (.leaf (7, 2) (6, 1) 1600)) (.leaf (7, 2) (0, 7) 1132)) (.leaf (7, 2) (0, 8) 1600)))

def part3 : Tree :=
  (.fork (7, 2) (.fork (0, 8) (.fork (0, 7) (.fork (6, 1) (.fork (1, 6) .star (.fork (2, 7) .star (.leaf (1, 6) (2, 7) 1600))) (.leaf (2, 6) (6, 1) 1600)) (.fork (2, 7) (.leaf (2, 6) (0, 7) 2263) (.leaf (2, 6) (0, 7) 2263))) (.leaf (2, 6) (0, 8) 4526)) (.leaf (2, 6) (7, 2) 1600))

def part4 : Tree :=
  (.fork (7, 2) (.fork (0, 8) (.fork (0, 7) (.fork (6, 1) (.fork (1, 6) (.fork (2, 7) .star (.leaf (7, 0) (2, 7) 800)) (.leaf (7, 0) (1, 6) 1600)) (.leaf (7, 0) (6, 1) 1600)) (.leaf (7, 0) (0, 7) 1132)) (.leaf (7, 0) (0, 8) 1132)) (.fork (0, 8) (.fork (0, 7) (.fork (6, 1) (.fork (1, 6) (.fork (2, 7) .star (.leaf (7, 0) (2, 7) 800)) (.leaf (7, 2) (1, 6) 1132)) (.leaf (7, 0) (6, 1) 1600)) (.leaf (7, 0) (0, 7) 1132)) (.leaf (7, 0) (0, 8) 1132)))

def part5 : Tree :=
  (.fork (7, 2) (.fork (0, 8) (.fork (0, 7) (.fork (6, 1) (.fork (1, 6) (.fork (2, 7) .star (.leaf (8, 0) (2, 7) 1132)) (.leaf (8, 0) (1, 6) 1132)) (.leaf (8, 0) (6, 1) 1600)) (.leaf (8, 0) (0, 7) 1132)) (.leaf (8, 0) (0, 8) 1132)) (.leaf (8, 0) (7, 2) 1600))

def part6 : Tree :=
  (.fork (7, 2) (.fork (0, 8) (.fork (0, 7) (.fork (6, 1) (.fork (1, 6) (.fork (2, 7) .star (.leaf (7, 0) (2, 7) 800)) (.leaf (8, 0) (1, 6) 1132)) (.leaf (8, 0) (6, 1) 1600)) (.leaf (8, 0) (0, 7) 1132)) (.leaf (8, 0) (0, 8) 1132)) (.leaf (8, 0) (7, 2) 1600))

def part7 : Tree :=
  (.fork (0, 8) (.fork (0, 7) (.fork (6, 1) (.fork (1, 6) (.fork (2, 7) .star (.leaf (1, 8) (2, 7) 1600)) (.fork (2, 7) .star (.leaf (1, 8) (2, 7) 1600))) (.leaf (1, 8) (6, 1) 1132)) (.leaf (1, 8) (0, 7) 3200)) (.fork (0, 7) (.fork (6, 1) (.fork (1, 6) (.fork (2, 7) .star (.leaf (1, 8) (2, 7) 1600)) (.leaf (0, 8) (1, 6) 1600)) (.leaf (1, 8) (6, 1) 1132)) (.leaf (1, 8) (0, 7) 3200)))

def part8 : Tree :=
  (.fork (1, 8) (.fork (8, 0) (.fork (7, 0) (.fork (2, 6) part2 part3) (.fork (2, 6) part4 (.leaf (7, 0) (2, 6) 3200))) (.fork (7, 0) (.fork (2, 6) part5 (.leaf (8, 0) (2, 6) 3200)) (.fork (2, 6) part6 (.leaf (8, 0) (2, 6) 3200)))) (.fork (8, 0) (.fork (7, 0) (.fork (2, 6) (.fork (7, 2) part7 (.leaf (1, 8) (7, 2) 3200)) (.fork (1, 6) (.leaf (1, 8) (2, 6) 3200) (.leaf (1, 8) (2, 6) 3200))) (.leaf (1, 8) (7, 0) 3200)) (.leaf (1, 8) (8, 0) 2263)))

def part9 : Tree :=
  (.fork (0, 8) (.fork (0, 7) (.fork (6, 1) (.fork (1, 6) (.fork (2, 7) .star (.leaf (8, 1) (2, 7) 1600)) (.leaf (8, 1) (1, 6) 800)) (.fork (1, 6) (.fork (2, 7) .star (.leaf (6, 1) (2, 7) 1132)) (.leaf (8, 1) (1, 6) 800))) (.leaf (8, 1) (0, 7) 2263)) (.leaf (8, 1) (0, 8) 1600))

def part10 : Tree :=
  (.fork (7, 2) (.fork (0, 8) (.fork (0, 7) (.fork (6, 1) (.fork (1, 6) (.fork (2, 7) .star (.leaf (8, 0) (2, 7) 1132)) (.leaf (8, 1) (1, 6) 800)) (.leaf (8, 0) (6, 1) 1600)) (.leaf (8, 0) (0, 7) 1132)) (.leaf (8, 0) (0, 8) 1132)) (.leaf (8, 0) (7, 2) 1600))

def part11 : Tree :=
  (.fork (1, 8) (.fork (8, 0) (.fork (7, 0) (.fork (2, 6) (.fork (7, 2) part9 (.leaf (8, 1) (7, 2) 2263)) (.leaf (8, 1) (2, 6) 3200)) (.leaf (8, 1) (7, 0) 3200)) (.fork (7, 0) (.fork (2, 6) part10 (.leaf (8, 1) (2, 6) 3200)) (.leaf (8, 1) (7, 0) 3200))) (.leaf (8, 1) (1, 8) 3200))

def part12 : Tree :=
  (.fork (0, 8) (.fork (0, 7) (.fork (6, 1) (.fork (1, 6) (.fork (2, 7) .star (.leaf (6, 2) (2, 7) 800)) (.leaf (6, 2) (1, 6) 800)) (.fork (1, 6) (.fork (2, 7) .star (.leaf (6, 2) (2, 7) 800)) (.leaf (6, 2) (1, 6) 800))) (.leaf (6, 2) (0, 7) 2263)) (.leaf (6, 2) (0, 8) 3200))

def part13 : Tree :=
  (.fork (2, 6) (.fork (7, 2) part12 (.fork (0, 8) (.fork (0, 7) (.fork (6, 1) (.fork (1, 6) (.fork (2, 7) .star (.leaf (6, 2) (2, 7) 800)) (.leaf (6, 2) (1, 6) 800)) (.leaf (7, 2) (6, 1) 1600)) (.leaf (7, 2) (0, 7) 1132)) (.leaf (7, 2) (0, 8) 1600))) (.leaf (6, 2) (2, 6) 3200))

def part14 : Tree :=
  (.fork (8, 1) (.fork (1, 8) (.fork (8, 0) (.fork (7, 0) part13 (.fork (7, 2) (.leaf (6, 2) (7, 0) 2263) (.leaf (6, 2) (7, 0) 2263))) (.leaf (6, 2) (8, 0) 4526)) (.leaf (6, 2) (1, 8) 4526)) (.fork (6, 1) (.leaf (6, 2) (8, 1) 3200) (.leaf (6, 2) (8, 1) 3200)))

def tree : Tree :=
  (.fork (6, 2) (.fork (8, 1) part8 part11) part14)

theorem checked : tree.check 1 (old 1) (occupied (old 1)) ∅ ∅=true := by decide +kernel

theorem total : tree.price=175376 := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Grouped.DSOld
