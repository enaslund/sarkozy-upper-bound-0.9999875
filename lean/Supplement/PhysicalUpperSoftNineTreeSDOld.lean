module

public import Supplement.PhysicalUpperSoftNineTree

/-! The disjoint two-witness tree and exact rational price for the SDOld channel. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Grouped.SDOld
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

def part0 : Tree :=
  (.fork (3, 2) (.fork (0, 8) (.fork (6, 5) .star (.fork (2, 3) .star (.leaf (6, 5) (2, 3) 1132))) (.fork (6, 5) (.fork (2, 3) .star (.leaf (0, 8) (2, 3) 1132)) (.leaf (0, 8) (6, 5) 1600))) (.fork (0, 8) (.fork (6, 5) (.fork (2, 3) .star (.leaf (3, 2) (2, 3) 800)) (.leaf (3, 2) (6, 5) 1600)) (.leaf (3, 2) (0, 8) 1600)))

def part1 : Tree :=
  (.fork (2, 6) (.fork (8, 0) part0 (.fork (3, 2) (.fork (0, 8) (.fork (6, 5) (.fork (2, 3) .star (.leaf (8, 0) (2, 3) 1600)) (.leaf (8, 0) (6, 5) 1132)) (.leaf (8, 0) (0, 8) 800)) (.leaf (8, 0) (3, 2) 1132))) (.fork (8, 0) (.fork (3, 2) (.fork (0, 8) (.fork (6, 5) .star (.leaf (2, 6) (6, 5) 1132)) (.leaf (2, 6) (0, 8) 2263)) (.leaf (2, 6) (3, 2) 1132)) (.leaf (2, 6) (8, 0) 2263)))

def part2 : Tree :=
  (.fork (8, 0) (.fork (3, 2) (.fork (0, 8) (.fork (6, 5) (.fork (2, 3) .star (.leaf (5, 0) (2, 3) 1600)) (.leaf (5, 0) (6, 5) 800)) (.leaf (5, 0) (0, 8) 800)) (.leaf (5, 0) (3, 2) 1600)) (.fork (3, 2) (.fork (0, 8) (.fork (6, 5) (.fork (2, 3) .star (.leaf (5, 0) (2, 3) 1600)) (.leaf (5, 0) (6, 5) 800)) (.leaf (5, 0) (0, 8) 800)) (.leaf (8, 0) (3, 2) 1132)))

def part3 : Tree :=
  (.fork (3, 2) (.fork (0, 8) (.fork (6, 5) (.fork (2, 3) .star (.leaf (3, 8) (2, 3) 800)) (.leaf (3, 8) (6, 5) 1600)) (.fork (6, 5) (.fork (2, 3) .star (.leaf (3, 8) (2, 3) 800)) (.leaf (3, 8) (6, 5) 1600))) (.fork (0, 8) (.fork (6, 5) (.fork (2, 3) .star (.leaf (3, 8) (2, 3) 800)) (.leaf (3, 8) (6, 5) 1600)) (.leaf (3, 2) (0, 8) 1600)))

def part4 : Tree :=
  (.fork (3, 2) (.fork (0, 8) (.fork (6, 5) (.fork (2, 3) .star (.leaf (6, 2) (2, 3) 800)) (.fork (2, 3) .star (.leaf (6, 2) (2, 3) 800))) (.leaf (6, 2) (0, 8) 2263)) (.fork (0, 8) (.fork (6, 5) (.fork (2, 3) .star (.leaf (6, 2) (2, 3) 800)) (.leaf (3, 2) (6, 5) 1600)) (.leaf (3, 2) (0, 8) 1600)))

def part5 : Tree :=
  (.fork (6, 2) (.fork (3, 8) (.fork (5, 0) part1 (.fork (2, 6) part2 (.leaf (5, 0) (2, 6) 3200))) (.fork (5, 0) (.fork (2, 6) (.fork (8, 0) part3 (.leaf (3, 8) (8, 0) 1600)) (.leaf (3, 8) (2, 6) 3200)) (.leaf (3, 8) (5, 0) 3200))) (.fork (3, 8) (.fork (5, 0) (.fork (2, 6) (.fork (8, 0) part4 (.leaf (6, 2) (8, 0) 3200)) (.leaf (6, 2) (2, 6) 2263)) (.leaf (6, 2) (5, 0) 3200)) (.fork (3, 2) (.leaf (6, 2) (3, 8) 3200) (.leaf (6, 2) (3, 8) 3200))))

def part6 : Tree :=
  (.fork (3, 2) (.fork (0, 8) (.fork (6, 5) (.fork (2, 3) .star (.leaf (0, 5) (2, 3) 1600)) (.fork (2, 3) .star (.leaf (6, 5) (2, 3) 1132))) (.fork (6, 5) (.fork (2, 3) .star (.leaf (0, 8) (2, 3) 1132)) (.leaf (0, 8) (6, 5) 1600))) (.leaf (0, 5) (3, 2) 3200))

def part7 : Tree :=
  (.fork (6, 2) (.fork (3, 8) (.fork (5, 0) (.fork (2, 6) (.fork (8, 0) part6 (.leaf (0, 5) (8, 0) 1600)) (.leaf (0, 5) (2, 6) 3200)) (.leaf (0, 5) (5, 0) 2263)) (.fork (0, 8) (.leaf (0, 5) (3, 8) 3200) (.leaf (0, 5) (3, 8) 3200))) (.fork (6, 5) (.leaf (0, 5) (6, 2) 3200) (.leaf (0, 5) (6, 2) 3200)))

def part8 : Tree :=
  (.fork (8, 0) (.fork (3, 2) (.fork (0, 8) (.fork (6, 5) .star (.leaf (8, 3) (6, 5) 2263)) (.leaf (8, 3) (0, 8) 1132)) (.leaf (8, 3) (3, 2) 1132)) (.fork (3, 2) (.fork (0, 8) (.fork (6, 5) (.fork (2, 3) .star (.leaf (8, 0) (2, 3) 1600)) (.leaf (8, 0) (6, 5) 1132)) (.leaf (8, 0) (0, 8) 800)) (.leaf (8, 3) (3, 2) 1132)))

def part9 : Tree :=
  (.fork (6, 2) (.fork (3, 8) (.fork (5, 0) (.fork (2, 6) part8 (.fork (2, 3) (.leaf (8, 3) (2, 6) 2263) (.leaf (8, 3) (2, 6) 2263))) (.fork (8, 0) (.leaf (8, 3) (5, 0) 2263) (.leaf (8, 3) (5, 0) 2263))) (.leaf (8, 3) (3, 8) 3200)) (.leaf (8, 3) (6, 2) 4526))

def part10 : Tree :=
  (.fork (2, 6) (.fork (8, 0) (.fork (3, 2) (.fork (0, 8) (.fork (6, 5) (.fork (2, 3) .star (.leaf (5, 6) (2, 3) 1600)) (.leaf (5, 6) (6, 5) 800)) (.leaf (5, 6) (0, 8) 1132)) (.leaf (5, 6) (3, 2) 1132)) (.leaf (5, 6) (8, 0) 1600)) (.fork (8, 0) (.fork (3, 2) (.fork (0, 8) (.fork (6, 5) (.fork (2, 3) .star (.leaf (5, 6) (2, 3) 1600)) (.leaf (5, 6) (6, 5) 800)) (.leaf (5, 6) (0, 8) 1132)) (.leaf (5, 6) (3, 2) 1132)) (.leaf (5, 6) (8, 0) 1600)))

def part11 : Tree :=
  (.fork (2, 6) (.fork (8, 0) (.fork (3, 2) (.fork (0, 8) (.fork (6, 5) (.fork (2, 3) .star (.leaf (5, 6) (2, 3) 1600)) (.leaf (5, 6) (6, 5) 800)) (.leaf (5, 0) (0, 8) 800)) (.leaf (5, 6) (3, 2) 1132)) (.leaf (5, 6) (8, 0) 1600)) (.leaf (5, 0) (2, 6) 3200))

def tree : Tree :=
  (.fork (5, 6) (.fork (8, 3) (.fork (0, 5) part5 part7) (.fork (0, 5) part9 (.leaf (8, 3) (0, 5) 4526))) (.fork (8, 3) (.fork (0, 5) (.fork (6, 2) (.fork (3, 8) (.fork (5, 0) part10 part11) (.leaf (5, 6) (3, 8) 6400)) (.leaf (5, 6) (6, 2) 3200)) (.leaf (5, 6) (0, 5) 3200)) (.leaf (5, 6) (8, 3) 6400)))

theorem checked : tree.check 2 (old 2) (occupied (old 2)) ∅ ∅=true := by decide +kernel

theorem total : tree.price=171258 := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Grouped.SDOld
