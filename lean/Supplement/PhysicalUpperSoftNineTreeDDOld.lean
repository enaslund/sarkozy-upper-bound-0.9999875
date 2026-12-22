module

public import Supplement.PhysicalUpperSoftNineTree

/-! The disjoint two-witness tree and exact rational price for the DDOld channel. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Grouped.DDOld
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

def part0 : Tree :=
  (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) .star (.fork (8, 0) .star (.leaf (0, 8) (8, 0) 3200))) (.fork (0, 8) .star (.leaf (8, 3) (0, 8) 3200))) (.fork (8, 3) (.fork (0, 8) .star (.leaf (8, 1) (0, 8) 3200)) (.fork (0, 8) .star (.leaf (8, 1) (0, 8) 3200))))

def part1 : Tree :=
  (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) .star (.leaf (5, 0) (0, 8) 3200)) (.fork (8, 0) (.leaf (5, 0) (8, 3) 3200) (.leaf (5, 0) (8, 3) 3200))) (.fork (8, 0) (.leaf (5, 0) (8, 1) 4526) (.leaf (5, 0) (8, 1) 4526))) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) .star (.leaf (5, 0) (0, 8) 3200)) (.fork (8, 0) (.leaf (5, 0) (8, 3) 3200) (.leaf (5, 0) (8, 3) 3200))) (.fork (8, 0) (.leaf (5, 0) (8, 1) 4526) (.leaf (5, 0) (8, 1) 4526))))

def part2 : Tree :=
  (.fork (5, 0) (.fork (7, 0) part0 (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) .star (.leaf (7, 0) (0, 8) 3200)) (.fork (8, 0) (.leaf (7, 0) (8, 3) 3200) (.leaf (7, 0) (8, 3) 3200))) (.fork (8, 0) (.leaf (7, 0) (8, 1) 4526) (.leaf (7, 0) (8, 1) 4526)))) part1)

def part3 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (3, 8) (8, 0) 2263)) (.fork (8, 0) .star (.leaf (3, 8) (8, 0) 2263))) (.leaf (3, 8) (8, 3) 3200)) (.leaf (3, 8) (8, 1) 4526)) (.leaf (3, 8) (7, 0) 4526)) (.leaf (3, 8) (5, 0) 6400))

def part4 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (1, 8) (8, 0) 2263)) (.fork (8, 0) .star (.leaf (1, 8) (8, 0) 2263))) (.leaf (1, 8) (8, 3) 3200)) (.leaf (1, 8) (8, 1) 4526)) (.leaf (1, 8) (7, 0) 4526)) (.leaf (1, 8) (5, 0) 6400))

def part5 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (1, 8) (8, 0) 2263)) (.fork (8, 0) .star (.leaf (1, 8) (8, 0) 2263))) (.leaf (1, 8) (8, 3) 3200)) (.leaf (1, 8) (8, 1) 4526)) (.leaf (1, 8) (7, 0) 4526)) (.leaf (1, 8) (5, 0) 6400))

def part6 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (0, 7) (8, 0) 2263)) (.fork (8, 0) .star (.leaf (0, 7) (8, 0) 2263))) (.leaf (0, 7) (8, 3) 4526)) (.leaf (0, 7) (8, 1) 6400)) (.leaf (0, 7) (7, 0) 3200)) (.leaf (0, 7) (5, 0) 4526))

def part7 : Tree :=
  (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) part2 part3) (.fork (3, 8) part4 part5)) (.fork (1, 8) (.fork (3, 8) part6 (.fork (0, 8) (.leaf (0, 7) (3, 8) 3200) (.leaf (0, 7) (3, 8) 3200))) (.fork (0, 8) (.leaf (0, 7) (1, 8) 4526) (.leaf (0, 7) (1, 8) 4526))))

def part8 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (0, 5) (8, 0) 2263)) (.fork (8, 0) .star (.leaf (0, 5) (8, 0) 2263))) (.leaf (0, 5) (8, 3) 4526)) (.leaf (0, 5) (8, 1) 6400)) (.leaf (0, 5) (7, 0) 3200)) (.leaf (0, 5) (5, 0) 4526))

def part9 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (0, 5) (8, 0) 2263)) (.fork (8, 0) .star (.leaf (0, 5) (8, 0) 2263))) (.leaf (0, 5) (8, 3) 4526)) (.leaf (0, 5) (8, 1) 6400)) (.leaf (0, 5) (7, 0) 3200)) (.leaf (0, 5) (5, 0) 4526))

def part10 : Tree :=
  (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) part8 (.fork (0, 8) (.leaf (0, 5) (3, 8) 3200) (.leaf (0, 5) (3, 8) 3200))) (.fork (0, 8) (.leaf (0, 5) (1, 8) 4526) (.leaf (0, 5) (1, 8) 4526))) (.fork (1, 8) (.fork (3, 8) part9 (.fork (0, 8) (.leaf (0, 5) (3, 8) 3200) (.leaf (0, 5) (3, 8) 3200))) (.fork (0, 8) (.leaf (0, 5) (1, 8) 4526) (.leaf (0, 5) (1, 8) 4526))))

def part11 : Tree :=
  (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (7, 2) (8, 0) 3200)) (.leaf (7, 2) (0, 8) 2263)) (.leaf (7, 2) (8, 3) 2263)) (.leaf (7, 2) (8, 1) 4526)) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (7, 2) (8, 0) 3200)) (.leaf (7, 2) (0, 8) 2263)) (.leaf (7, 2) (8, 3) 2263)) (.leaf (7, 2) (8, 1) 4526)))

def part12 : Tree :=
  (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) (.fork (5, 0) part11 (.fork (7, 0) (.leaf (7, 2) (5, 0) 3200) (.leaf (7, 2) (5, 0) 3200))) (.leaf (7, 2) (3, 8) 4526)) (.leaf (7, 2) (1, 8) 6400)) (.leaf (7, 2) (0, 7) 2263)) (.leaf (7, 2) (0, 5) 4526))

def part13 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (6, 5) (8, 0) 2263)) (.leaf (6, 5) (0, 8) 3200)) (.leaf (6, 5) (8, 3) 3200)) (.leaf (6, 5) (8, 1) 4526)) (.leaf (6, 5) (7, 0) 2263)) (.leaf (6, 5) (5, 0) 2263))

def part14 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (6, 5) (8, 0) 2263)) (.leaf (6, 5) (0, 8) 3200)) (.leaf (6, 5) (8, 3) 3200)) (.leaf (6, 5) (8, 1) 4526)) (.leaf (6, 5) (7, 0) 2263)) (.leaf (6, 5) (5, 0) 2263))

def part15 : Tree :=
  (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) part13 (.leaf (6, 5) (3, 8) 3200)) (.leaf (6, 5) (1, 8) 3200)) (.leaf (6, 5) (0, 7) 3200)) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) part14 (.leaf (6, 5) (3, 8) 3200)) (.leaf (6, 5) (1, 8) 3200)) (.leaf (6, 5) (0, 7) 3200)))

def part16 : Tree :=
  (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (6, 1) (8, 0) 3200)) (.leaf (6, 1) (0, 8) 2263)) (.leaf (6, 1) (8, 3) 3200)) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (6, 1) (8, 0) 3200)) (.leaf (6, 1) (0, 8) 2263)) (.leaf (6, 1) (8, 3) 3200)))

def part17 : Tree :=
  (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) (.fork (5, 0) (.fork (7, 0) part16 (.leaf (6, 1) (7, 0) 4526)) (.leaf (6, 1) (5, 0) 4526)) (.leaf (6, 1) (3, 8) 3200)) (.leaf (6, 1) (1, 8) 3200)) (.leaf (6, 1) (0, 7) 4526)) (.leaf (6, 1) (0, 5) 6400))

def part18 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (6, 5) (8, 0) 2263)) (.leaf (6, 1) (0, 8) 2263)) (.leaf (6, 1) (8, 3) 3200)) (.leaf (6, 5) (8, 1) 4526)) (.leaf (6, 5) (7, 0) 2263)) (.leaf (6, 5) (5, 0) 2263))

def part19 : Tree :=
  (.fork (6, 5) (.fork (7, 2) part17 (.leaf (6, 1) (7, 2) 3200)) (.fork (7, 2) (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) part18 (.leaf (6, 1) (3, 8) 3200)) (.leaf (6, 1) (1, 8) 3200)) (.leaf (6, 5) (0, 7) 3200)) (.leaf (6, 1) (0, 5) 6400)) (.leaf (6, 1) (7, 2) 3200)))

def part20 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (5, 6) (8, 0) 3200)) (.leaf (5, 6) (0, 8) 2263)) (.leaf (5, 6) (8, 3) 3200)) (.leaf (5, 6) (8, 1) 3200)) (.leaf (5, 6) (7, 0) 3200)) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (5, 6) (8, 0) 3200)) (.leaf (5, 6) (0, 8) 2263)) (.leaf (5, 6) (8, 3) 3200)) (.leaf (5, 6) (8, 1) 3200)) (.leaf (5, 6) (7, 0) 3200)))

def part21 : Tree :=
  (.fork (6, 5) (.fork (7, 2) (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) part20 (.leaf (5, 6) (3, 8) 4526)) (.leaf (5, 6) (1, 8) 6400)) (.leaf (5, 6) (0, 7) 3200)) (.leaf (5, 6) (0, 5) 3200)) (.leaf (5, 6) (7, 2) 3200)) (.leaf (5, 6) (6, 5) 1600))

def part22 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (3, 2) (8, 0) 2263)) (.leaf (3, 2) (0, 8) 3200)) (.leaf (3, 2) (8, 3) 1600)) (.leaf (3, 2) (8, 1) 3200)) (.leaf (3, 2) (7, 0) 3200)) (.leaf (3, 2) (5, 0) 4526))

def part23 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (3, 2) (8, 0) 2263)) (.leaf (3, 2) (0, 8) 3200)) (.leaf (3, 2) (8, 3) 1600)) (.leaf (3, 2) (8, 1) 3200)) (.leaf (3, 2) (7, 0) 3200)) (.leaf (3, 2) (5, 0) 4526))

def part24 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (3, 2) (8, 0) 2263)) (.leaf (7, 2) (0, 8) 2263)) (.leaf (3, 2) (8, 3) 1600)) (.leaf (3, 2) (8, 1) 3200)) (.leaf (3, 2) (7, 0) 3200)) (.leaf (3, 2) (5, 0) 4526))

def part25 : Tree :=
  (.fork (7, 2) (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) part22 part23) (.fork (3, 8) (.leaf (3, 2) (1, 8) 3200) (.leaf (3, 2) (1, 8) 3200))) (.leaf (3, 2) (0, 7) 3200)) (.leaf (3, 2) (0, 5) 6400)) (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) part24 (.leaf (7, 2) (3, 8) 4526)) (.fork (3, 8) (.leaf (3, 2) (1, 8) 3200) (.leaf (3, 2) (1, 8) 3200))) (.leaf (7, 2) (0, 7) 2263)) (.leaf (7, 2) (0, 5) 4526)))

def part26 : Tree :=
  (.fork (3, 2) (.fork (5, 6) (.fork (6, 1) (.fork (6, 5) (.fork (7, 2) (.fork (0, 5) part7 part10) part12) (.fork (7, 2) part15 (.leaf (6, 5) (7, 2) 3200))) part19) (.fork (6, 1) part21 (.leaf (5, 6) (6, 1) 2263))) (.fork (5, 6) (.fork (6, 1) (.fork (6, 5) part25 (.leaf (3, 2) (6, 5) 4526)) (.leaf (3, 2) (6, 1) 6400)) (.leaf (3, 2) (5, 6) 4526)))

def part27 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (2, 7) (8, 0) 2263)) (.leaf (2, 7) (0, 8) 3200)) (.leaf (2, 7) (8, 3) 3200)) (.leaf (2, 7) (8, 1) 4526)) (.leaf (2, 7) (7, 0) 1600)) (.leaf (2, 7) (5, 0) 3200))

def part28 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (2, 7) (8, 0) 2263)) (.leaf (2, 7) (0, 8) 3200)) (.leaf (2, 7) (8, 3) 3200)) (.leaf (2, 7) (8, 1) 4526)) (.leaf (2, 7) (7, 0) 1600)) (.leaf (2, 7) (5, 0) 3200))

def part29 : Tree :=
  (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) part27 (.leaf (2, 7) (3, 8) 2263)) (.leaf (2, 7) (1, 8) 4526)) (.fork (1, 8) (.fork (3, 8) part28 (.leaf (2, 7) (3, 8) 2263)) (.leaf (2, 7) (1, 8) 4526))) (.fork (0, 7) (.leaf (2, 7) (0, 5) 3200) (.leaf (2, 7) (0, 5) 3200)))

def part30 : Tree :=
  (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (2, 3) (8, 0) 3200)) (.leaf (2, 3) (0, 8) 2263)) (.fork (0, 8) (.fork (8, 0) .star (.leaf (2, 3) (8, 0) 3200)) (.leaf (2, 3) (0, 8) 2263))) (.fork (8, 3) (.leaf (2, 3) (8, 1) 3200) (.leaf (2, 3) (8, 1) 3200)))

def part31 : Tree :=
  (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) (.fork (5, 0) (.fork (7, 0) part30 (.leaf (2, 3) (7, 0) 3200)) (.leaf (2, 3) (5, 0) 6400)) (.leaf (2, 3) (3, 8) 2263)) (.leaf (2, 3) (1, 8) 4526)) (.leaf (2, 3) (0, 7) 4526)) (.leaf (2, 3) (0, 5) 6400))

def part32 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (2, 7) (8, 0) 2263)) (.leaf (2, 3) (0, 8) 2263)) (.leaf (2, 7) (8, 3) 3200)) (.leaf (2, 7) (8, 1) 4526)) (.leaf (2, 7) (7, 0) 1600)) (.leaf (2, 7) (5, 0) 3200))

def part33 : Tree :=
  (.fork (6, 5) (.fork (7, 2) (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) part32 (.leaf (2, 3) (3, 8) 2263)) (.leaf (2, 3) (1, 8) 4526)) (.leaf (2, 3) (0, 7) 4526)) (.leaf (2, 3) (0, 5) 6400)) (.leaf (2, 3) (7, 2) 1600)) (.leaf (2, 3) (6, 5) 3200))

def part34 : Tree :=
  (.fork (2, 7) (.fork (3, 2) (.fork (5, 6) (.fork (6, 1) (.fork (6, 5) (.fork (7, 2) part31 (.leaf (2, 3) (7, 2) 1600)) (.leaf (2, 3) (6, 5) 3200)) (.leaf (2, 3) (6, 1) 4526)) (.leaf (2, 3) (5, 6) 3200)) (.leaf (2, 3) (3, 2) 2263)) (.fork (3, 2) (.fork (5, 6) (.fork (6, 1) part33 (.leaf (2, 3) (6, 1) 4526)) (.leaf (2, 3) (5, 6) 3200)) (.leaf (2, 3) (3, 2) 2263)))

def part35 : Tree :=
  (.fork (2, 3) (.fork (2, 7) part26 (.fork (3, 2) (.fork (5, 6) (.fork (6, 1) (.fork (6, 5) (.fork (7, 2) part29 (.leaf (2, 7) (7, 2) 1600)) (.leaf (2, 7) (6, 5) 3200)) (.leaf (2, 7) (6, 1) 4526)) (.leaf (2, 7) (5, 6) 3200)) (.leaf (2, 7) (3, 2) 2263))) part34)

def part36 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (1, 6) (8, 0) 2263)) (.leaf (1, 6) (0, 8) 3200)) (.leaf (1, 6) (8, 3) 2263)) (.leaf (1, 6) (8, 1) 2263)) (.leaf (1, 6) (7, 0) 3200)) (.leaf (1, 6) (5, 0) 4526))

def part37 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (1, 6) (8, 0) 2263)) (.leaf (1, 6) (0, 8) 3200)) (.leaf (1, 6) (8, 3) 2263)) (.leaf (1, 6) (8, 1) 2263)) (.leaf (1, 6) (7, 0) 3200)) (.leaf (1, 6) (5, 0) 4526))

def part38 : Tree :=
  (.fork (6, 5) (.fork (7, 2) (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) part36 (.leaf (1, 6) (3, 8) 3200)) (.fork (3, 8) part37 (.leaf (1, 6) (3, 8) 3200))) (.leaf (1, 6) (0, 7) 4526)) (.leaf (1, 6) (0, 5) 4526)) (.leaf (1, 6) (7, 2) 3200)) (.leaf (1, 6) (6, 5) 1600))

def part39 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (1, 6) (8, 0) 2263)) (.leaf (5, 6) (0, 8) 2263)) (.leaf (1, 6) (8, 3) 2263)) (.leaf (1, 6) (8, 1) 2263)) (.leaf (1, 6) (7, 0) 3200)) (.leaf (1, 6) (5, 0) 4526))

def part40 : Tree :=
  (.fork (6, 5) (.fork (7, 2) (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) part39 (.leaf (1, 6) (3, 8) 3200)) (.leaf (5, 6) (1, 8) 6400)) (.leaf (5, 6) (0, 7) 3200)) (.leaf (5, 6) (0, 5) 3200)) (.leaf (1, 6) (7, 2) 3200)) (.leaf (1, 6) (6, 5) 1600))

def tree : Tree :=
  (.fork (1, 6) part35 (.fork (2, 3) (.fork (2, 7) (.fork (3, 2) (.fork (5, 6) (.fork (6, 1) part38 (.leaf (1, 6) (6, 1) 2263)) (.fork (6, 1) part40 (.leaf (1, 6) (6, 1) 2263))) (.leaf (1, 6) (3, 2) 6400)) (.leaf (1, 6) (2, 7) 4526)) (.leaf (1, 6) (2, 3) 6400)))

theorem checked : tree.check 0 (old 0) (occupied (old 0)) ∅ ∅=true := by decide +kernel

theorem total : tree.price=895066 := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Grouped.DDOld
