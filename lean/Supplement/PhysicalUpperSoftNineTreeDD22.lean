module

public import Supplement.PhysicalUpperSoftNineTree

/-! The disjoint two-witness tree and exact rational price for the DD22 channel. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Grouped.DD22
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

def part0 : Tree :=
  (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) .star (.fork (8, 0) .star (.leaf (0, 8) (8, 0) 1922))) (.fork (0, 8) .star (.leaf (8, 3) (0, 8) 1922))) (.fork (8, 3) (.fork (0, 8) .star (.leaf (8, 1) (0, 8) 1922)) (.fork (0, 8) .star (.leaf (8, 1) (0, 8) 1490))))

def part1 : Tree :=
  (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) .star (.leaf (5, 0) (0, 8) 1922)) (.fork (8, 0) (.leaf (5, 0) (8, 3) 1922) (.leaf (5, 0) (8, 3) 1490))) (.fork (8, 0) (.leaf (5, 0) (8, 1) 2719) (.leaf (5, 0) (8, 1) 2107))) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) .star (.leaf (5, 0) (0, 8) 1490)) (.fork (8, 0) (.leaf (5, 0) (8, 3) 1490) (.leaf (5, 0) (8, 3) 1155))) (.fork (8, 0) (.leaf (5, 0) (8, 1) 2107) (.leaf (5, 0) (8, 1) 1633))))

def part2 : Tree :=
  (.fork (5, 0) (.fork (7, 0) part0 (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) .star (.leaf (7, 0) (0, 8) 1922)) (.fork (8, 0) (.leaf (7, 0) (8, 3) 1922) (.leaf (7, 0) (8, 3) 1490))) (.fork (8, 0) (.leaf (7, 0) (8, 1) 2719) (.leaf (7, 0) (8, 1) 2107)))) part1)

def part3 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (3, 8) (8, 0) 1360)) (.fork (8, 0) .star (.leaf (3, 8) (8, 0) 1054))) (.leaf (3, 8) (8, 3) 1922)) (.leaf (3, 8) (8, 1) 2719)) (.leaf (3, 8) (7, 0) 2719)) (.leaf (3, 8) (5, 0) 3844))

def part4 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (1, 8) (8, 0) 1360)) (.fork (8, 0) .star (.leaf (1, 8) (8, 0) 1054))) (.leaf (1, 8) (8, 3) 1922)) (.leaf (1, 8) (8, 1) 2719)) (.leaf (1, 8) (7, 0) 2719)) (.leaf (1, 8) (5, 0) 3844))

def part5 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (1, 8) (8, 0) 1054)) (.fork (8, 0) .star (.leaf (1, 8) (8, 0) 817))) (.leaf (1, 8) (8, 3) 1490)) (.leaf (1, 8) (8, 1) 2107)) (.leaf (1, 8) (7, 0) 2107)) (.leaf (1, 8) (5, 0) 2980))

def part6 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (0, 7) (8, 0) 1360)) (.fork (8, 0) .star (.leaf (0, 7) (8, 0) 1054))) (.leaf (0, 7) (8, 3) 2719)) (.leaf (0, 7) (8, 1) 3844)) (.leaf (0, 7) (7, 0) 1922)) (.leaf (0, 7) (5, 0) 2719))

def part7 : Tree :=
  (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) part2 part3) (.fork (3, 8) part4 part5)) (.fork (1, 8) (.fork (3, 8) part6 (.fork (0, 8) (.leaf (0, 7) (3, 8) 1922) (.leaf (0, 7) (3, 8) 1490))) (.fork (0, 8) (.leaf (0, 7) (1, 8) 2719) (.leaf (0, 7) (1, 8) 2107))))

def part8 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (0, 5) (8, 0) 1360)) (.fork (8, 0) .star (.leaf (0, 5) (8, 0) 1054))) (.leaf (0, 5) (8, 3) 2719)) (.leaf (0, 5) (8, 1) 3844)) (.leaf (0, 5) (7, 0) 1922)) (.leaf (0, 5) (5, 0) 2719))

def part9 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (0, 5) (8, 0) 1054)) (.fork (8, 0) .star (.leaf (0, 5) (8, 0) 817))) (.leaf (0, 5) (8, 3) 2107)) (.leaf (0, 5) (8, 1) 2980)) (.leaf (0, 5) (7, 0) 1490)) (.leaf (0, 5) (5, 0) 2107))

def part10 : Tree :=
  (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) part8 (.fork (0, 8) (.leaf (0, 5) (3, 8) 1922) (.leaf (0, 5) (3, 8) 1490))) (.fork (0, 8) (.leaf (0, 5) (1, 8) 2719) (.leaf (0, 5) (1, 8) 2107))) (.fork (1, 8) (.fork (3, 8) part9 (.fork (0, 8) (.leaf (0, 5) (3, 8) 1490) (.leaf (0, 5) (3, 8) 1155))) (.fork (0, 8) (.leaf (0, 5) (1, 8) 2107) (.leaf (0, 5) (1, 8) 1633))))

def part11 : Tree :=
  (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (7, 3) (8, 0) 2480)) (.leaf (7, 3) (0, 8) 1240)) (.fork (0, 8) (.fork (8, 0) .star (.leaf (7, 3) (8, 0) 1922)) (.leaf (7, 3) (0, 8) 961))) (.fork (8, 3) (.leaf (7, 3) (8, 1) 2480) (.leaf (7, 3) (8, 1) 1922)))

def part12 : Tree :=
  (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (7, 3) (8, 0) 1922)) (.leaf (7, 3) (0, 8) 961)) (.fork (8, 0) (.leaf (7, 0) (8, 3) 1922) (.leaf (7, 0) (8, 3) 2980))) (.fork (8, 3) (.leaf (7, 3) (8, 1) 1922) (.leaf (7, 3) (8, 1) 1490)))

def part13 : Tree :=
  (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) (.fork (5, 0) (.fork (7, 0) part11 part12) (.fork (7, 0) (.leaf (7, 3) (5, 0) 3508) (.leaf (7, 3) (5, 0) 2719))) (.leaf (7, 3) (3, 8) 3508)) (.leaf (7, 3) (1, 8) 4960)) (.leaf (7, 3) (0, 7) 3508)) (.leaf (7, 3) (0, 5) 4960))

def part14 : Tree :=
  (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (7, 2) (8, 0) 1922)) (.leaf (7, 2) (0, 8) 1360)) (.leaf (7, 2) (8, 3) 1360)) (.leaf (7, 2) (8, 1) 2719)) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (7, 2) (8, 0) 1490)) (.leaf (7, 2) (0, 8) 1054)) (.leaf (7, 2) (8, 3) 1054)) (.leaf (7, 2) (8, 1) 2107)))

def part15 : Tree :=
  (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) (.fork (5, 0) part14 (.fork (7, 0) (.leaf (7, 2) (5, 0) 1922) (.leaf (7, 2) (5, 0) 1490))) (.leaf (7, 2) (3, 8) 2719)) (.leaf (7, 2) (1, 8) 3844)) (.leaf (7, 2) (0, 7) 1360)) (.leaf (7, 2) (0, 5) 2719))

def part16 : Tree :=
  (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (7, 2) (8, 0) 1922)) (.leaf (7, 3) (0, 8) 961)) (.leaf (7, 2) (8, 3) 1360)) (.leaf (7, 2) (8, 1) 2719)) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (7, 2) (8, 0) 1490)) (.leaf (7, 3) (0, 8) 745)) (.leaf (7, 2) (8, 3) 1054)) (.leaf (7, 2) (8, 1) 2107)))

def part17 : Tree :=
  (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) (.fork (5, 0) part16 (.fork (7, 0) (.leaf (7, 2) (5, 0) 1922) (.leaf (7, 2) (5, 0) 1490))) (.leaf (7, 2) (3, 8) 2719)) (.leaf (7, 2) (1, 8) 3844)) (.leaf (7, 2) (0, 7) 1360)) (.leaf (7, 2) (0, 5) 2719))

def part18 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (6, 5) (8, 0) 1754)) (.leaf (6, 5) (0, 8) 2480)) (.leaf (6, 5) (8, 3) 2480)) (.leaf (6, 5) (8, 1) 3508)) (.leaf (6, 5) (7, 0) 1754)) (.leaf (6, 5) (5, 0) 1754))

def part19 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (6, 5) (8, 0) 1360)) (.leaf (6, 5) (0, 8) 1922)) (.leaf (6, 5) (8, 3) 1922)) (.leaf (6, 5) (8, 1) 2719)) (.leaf (6, 5) (7, 0) 1360)) (.leaf (6, 5) (5, 0) 1360))

def part20 : Tree :=
  (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) part18 (.leaf (6, 5) (3, 8) 2480)) (.leaf (6, 5) (1, 8) 2480)) (.leaf (6, 5) (0, 7) 2480)) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) part19 (.leaf (6, 5) (3, 8) 1922)) (.leaf (6, 5) (1, 8) 1922)) (.leaf (6, 5) (0, 7) 1922)))

def part21 : Tree :=
  (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (6, 1) (8, 0) 1922)) (.leaf (6, 1) (0, 8) 1360)) (.leaf (6, 1) (8, 3) 1922)) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (6, 1) (8, 0) 1490)) (.leaf (6, 1) (0, 8) 1054)) (.leaf (6, 1) (8, 3) 1490)))

def part22 : Tree :=
  (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) (.fork (5, 0) (.fork (7, 0) part21 (.leaf (6, 1) (7, 0) 2719)) (.leaf (6, 1) (5, 0) 2719)) (.leaf (6, 1) (3, 8) 1922)) (.leaf (6, 1) (1, 8) 1922)) (.leaf (6, 1) (0, 7) 2719)) (.leaf (6, 1) (0, 5) 3844))

def part23 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (6, 5) (8, 0) 1360)) (.leaf (6, 1) (0, 8) 1360)) (.leaf (6, 1) (8, 3) 1922)) (.leaf (6, 5) (8, 1) 2719)) (.leaf (6, 5) (7, 0) 1360)) (.leaf (6, 5) (5, 0) 1360))

def part24 : Tree :=
  (.fork (7, 2) (.fork (7, 3) (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) part23 (.leaf (6, 1) (3, 8) 1922)) (.leaf (6, 1) (1, 8) 1922)) (.leaf (6, 5) (0, 7) 1922)) (.leaf (6, 1) (0, 5) 3844)) (.leaf (6, 1) (7, 3) 3508)) (.leaf (6, 1) (7, 2) 2719))

def part25 : Tree :=
  (.fork (6, 1) (.fork (6, 5) (.fork (7, 2) (.fork (7, 3) (.fork (0, 5) part7 part10) part13) (.fork (7, 3) part15 part17)) (.fork (7, 2) (.fork (7, 3) part20 (.leaf (6, 5) (7, 3) 4526)) (.leaf (6, 5) (7, 2) 3508))) (.fork (6, 5) (.fork (7, 2) (.fork (7, 3) part22 (.leaf (6, 1) (7, 3) 3508)) (.leaf (6, 1) (7, 2) 2719)) part24))

def part26 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (3, 2) (8, 0) 1360)) (.leaf (3, 2) (0, 8) 1922)) (.leaf (3, 2) (8, 3) 961)) (.leaf (3, 2) (8, 1) 1922)) (.leaf (3, 2) (7, 0) 1922)) (.leaf (3, 2) (5, 0) 2719))

def part27 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (3, 2) (8, 0) 1054)) (.leaf (3, 2) (0, 8) 1490)) (.leaf (3, 2) (8, 3) 745)) (.leaf (3, 2) (8, 1) 1490)) (.leaf (3, 2) (7, 0) 1490)) (.leaf (3, 2) (5, 0) 2107))

def part28 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (3, 2) (8, 0) 1054)) (.leaf (7, 2) (0, 8) 1054)) (.leaf (3, 2) (8, 3) 745)) (.leaf (3, 2) (8, 1) 1490)) (.leaf (3, 2) (7, 0) 1490)) (.leaf (3, 2) (5, 0) 2107))

def part29 : Tree :=
  (.fork (7, 3) (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) part28 (.leaf (7, 2) (3, 8) 2107)) (.fork (3, 8) (.leaf (3, 2) (1, 8) 1490) (.leaf (3, 2) (1, 8) 1155))) (.leaf (7, 2) (0, 7) 1054)) (.leaf (7, 2) (0, 5) 2107)) (.leaf (3, 2) (7, 3) 1922))

def part30 : Tree :=
  (.fork (7, 2) (.fork (7, 3) (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) part26 part27) (.fork (3, 8) (.leaf (3, 2) (1, 8) 1922) (.leaf (3, 2) (1, 8) 1490))) (.leaf (3, 2) (0, 7) 1922)) (.leaf (3, 2) (0, 5) 3844)) (.leaf (3, 2) (7, 3) 2480)) part29)

def part31 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (2, 7) (8, 0) 1360)) (.leaf (2, 7) (0, 8) 1922)) (.leaf (2, 7) (8, 3) 1922)) (.leaf (2, 7) (8, 1) 2719)) (.leaf (2, 7) (7, 0) 961)) (.leaf (2, 7) (5, 0) 1922))

def part32 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (2, 7) (8, 0) 1054)) (.leaf (2, 7) (0, 8) 1490)) (.leaf (2, 7) (8, 3) 1490)) (.leaf (2, 7) (8, 1) 2107)) (.leaf (2, 7) (7, 0) 745)) (.leaf (2, 7) (5, 0) 1490))

def part33 : Tree :=
  (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) part31 (.leaf (2, 7) (3, 8) 1360)) (.leaf (2, 7) (1, 8) 2719)) (.fork (1, 8) (.fork (3, 8) part32 (.leaf (2, 7) (3, 8) 1054)) (.leaf (2, 7) (1, 8) 2107))) (.fork (0, 7) (.leaf (2, 7) (0, 5) 1922) (.leaf (2, 7) (0, 5) 1490)))

def part34 : Tree :=
  (.fork (2, 7) (.fork (3, 2) part25 (.fork (6, 1) (.fork (6, 5) part30 (.leaf (3, 2) (6, 5) 3508)) (.leaf (3, 2) (6, 1) 3844))) (.fork (3, 2) (.fork (6, 1) (.fork (6, 5) (.fork (7, 2) (.fork (7, 3) part33 (.leaf (2, 7) (7, 3) 2480)) (.leaf (2, 7) (7, 2) 1360)) (.leaf (2, 7) (6, 5) 2480)) (.leaf (2, 7) (6, 1) 2719)) (.leaf (2, 7) (3, 2) 1360)))

def part35 : Tree :=
  (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (2, 3) (8, 0) 1922)) (.leaf (2, 3) (0, 8) 1360)) (.fork (0, 8) (.fork (8, 0) .star (.leaf (2, 3) (8, 0) 1490)) (.leaf (2, 3) (0, 8) 1054))) (.fork (8, 3) (.leaf (2, 3) (8, 1) 1922) (.leaf (2, 3) (8, 1) 1490)))

def part36 : Tree :=
  (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) (.fork (5, 0) (.fork (7, 0) part35 (.leaf (2, 3) (7, 0) 1922)) (.leaf (2, 3) (5, 0) 3844)) (.leaf (2, 3) (3, 8) 1360)) (.leaf (2, 3) (1, 8) 2719)) (.leaf (2, 3) (0, 7) 2719)) (.leaf (2, 3) (0, 5) 3844))

def part37 : Tree :=
  (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (2, 3) (8, 0) 1922)) (.leaf (7, 3) (0, 8) 961)) (.fork (0, 8) (.fork (8, 0) .star (.leaf (2, 3) (8, 0) 1490)) (.leaf (7, 3) (0, 8) 745))) (.fork (8, 3) (.leaf (2, 3) (8, 1) 1922) (.leaf (2, 3) (8, 1) 1490)))

def part38 : Tree :=
  (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) (.fork (5, 0) (.fork (7, 0) part37 (.leaf (2, 3) (7, 0) 1922)) (.leaf (2, 3) (5, 0) 3844)) (.leaf (2, 3) (3, 8) 1360)) (.leaf (2, 3) (1, 8) 2719)) (.leaf (2, 3) (0, 7) 2719)) (.leaf (2, 3) (0, 5) 3844))

def part39 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (2, 7) (8, 0) 1054)) (.leaf (2, 3) (0, 8) 1054)) (.leaf (2, 7) (8, 3) 1490)) (.leaf (2, 7) (8, 1) 2107)) (.leaf (2, 7) (7, 0) 745)) (.leaf (2, 7) (5, 0) 1490))

def part40 : Tree :=
  (.fork (7, 3) (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) part39 (.leaf (2, 3) (3, 8) 1054)) (.leaf (2, 3) (1, 8) 2107)) (.leaf (2, 3) (0, 7) 2107)) (.fork (0, 7) (.leaf (2, 7) (0, 5) 1490) (.leaf (2, 7) (0, 5) 1155))) (.leaf (2, 7) (7, 3) 1922))

def part41 : Tree :=
  (.fork (2, 7) (.fork (3, 2) (.fork (6, 1) (.fork (6, 5) (.fork (7, 2) (.fork (7, 3) part36 part38) (.fork (7, 3) (.leaf (2, 3) (7, 2) 961) (.leaf (2, 3) (7, 2) 961))) (.leaf (2, 3) (6, 5) 3508)) (.leaf (2, 3) (6, 1) 3844)) (.leaf (2, 3) (3, 2) 1922)) (.fork (3, 2) (.fork (6, 1) (.fork (6, 5) (.fork (7, 2) part40 (.leaf (2, 7) (7, 2) 1054)) (.leaf (2, 7) (6, 5) 1922)) (.leaf (2, 7) (6, 1) 2107)) (.leaf (2, 7) (3, 2) 1054)))

def part42 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (1, 6) (8, 0) 1360)) (.leaf (1, 6) (0, 8) 1922)) (.leaf (1, 6) (8, 3) 1360)) (.leaf (1, 6) (8, 1) 1360)) (.leaf (1, 6) (7, 0) 1922)) (.leaf (1, 6) (5, 0) 2719))

def part43 : Tree :=
  (.fork (5, 0) (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) (.fork (8, 0) .star (.leaf (1, 6) (8, 0) 1054)) (.leaf (1, 6) (0, 8) 1490)) (.leaf (1, 6) (8, 3) 1054)) (.leaf (1, 6) (8, 1) 1054)) (.leaf (1, 6) (7, 0) 1490)) (.leaf (1, 6) (5, 0) 2107))

def part44 : Tree :=
  (.fork (7, 2) (.fork (7, 3) (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) part42 (.leaf (1, 6) (3, 8) 1922)) (.fork (3, 8) part43 (.leaf (1, 6) (3, 8) 1490))) (.leaf (1, 6) (0, 7) 2719)) (.leaf (1, 6) (0, 5) 2719)) (.leaf (1, 6) (7, 3) 3508)) (.leaf (1, 6) (7, 2) 2719))

def part45 : Tree :=
  (.fork (1, 6) (.fork (2, 3) part34 part41) (.fork (2, 3) (.fork (2, 7) (.fork (3, 2) (.fork (6, 1) (.fork (6, 5) part44 (.leaf (1, 6) (6, 5) 1240)) (.leaf (1, 6) (6, 1) 1360)) (.leaf (1, 6) (3, 2) 2719)) (.leaf (1, 6) (2, 7) 1922)) (.leaf (1, 6) (2, 3) 3844)))

def part46 : Tree :=
  (.fork (7, 0) (.fork (8, 1) (.fork (8, 3) (.fork (0, 8) .star (.leaf (8, 4) (0, 8) 1754)) (.fork (0, 8) .star (.leaf (8, 4) (0, 8) 1360))) (.fork (8, 3) (.fork (0, 8) .star (.leaf (8, 4) (0, 8) 1360)) (.fork (0, 8) .star (.leaf (8, 4) (0, 8) 1054)))) (.fork (8, 0) (.leaf (8, 4) (7, 0) 2480) (.leaf (8, 4) (7, 0) 1922)))

def part47 : Tree :=
  (.fork (0, 5) (.fork (0, 7) (.fork (1, 8) (.fork (3, 8) (.fork (5, 0) part46 (.fork (8, 0) (.leaf (8, 4) (5, 0) 3508) (.leaf (8, 4) (5, 0) 2719))) (.leaf (8, 4) (3, 8) 3508)) (.leaf (8, 4) (1, 8) 4960)) (.leaf (8, 4) (0, 7) 3508)) (.leaf (8, 4) (0, 5) 4960))

def part48 : Tree :=
  (.fork (6, 1) (.fork (6, 5) (.fork (7, 2) (.fork (7, 3) part47 (.fork (8, 3) (.leaf (8, 4) (7, 3) 3200) (.leaf (8, 4) (7, 3) 2480))) (.leaf (8, 4) (7, 2) 4960)) (.leaf (8, 4) (6, 5) 4526)) (.fork (8, 1) (.leaf (8, 4) (6, 1) 2480) (.leaf (8, 4) (6, 1) 1922)))

def tree : Tree :=
  (.fork (8, 4) part45 (.fork (1, 6) (.fork (2, 3) (.fork (2, 7) (.fork (3, 2) part48 (.leaf (8, 4) (3, 2) 3508)) (.leaf (8, 4) (2, 7) 3508)) (.fork (8, 3) (.leaf (8, 4) (2, 3) 3508) (.leaf (8, 4) (2, 3) 2719))) (.leaf (8, 4) (1, 6) 2480)))

theorem checked : tree.check 0 (new (k:=0) ((2:Fin 3),(2:Fin 3))) (occupied (new (k:=0) ((2:Fin 3),(2:Fin 3)))) ∅ ∅=true := by decide +kernel

theorem total : tree.price=630962 := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Grouped.DD22
