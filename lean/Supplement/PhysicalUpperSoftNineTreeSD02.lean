module

public import Supplement.PhysicalUpperSoftNineTree

/-! The disjoint two-witness tree and exact rational price for the SD02 channel. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Grouped.SD02
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

def part0 : Tree :=
  (.fork (1, 3) (.fork (3, 2) .star (.fork (2, 6) (.fork (2, 3) .star (.leaf (3, 2) (2, 3) 578)) (.leaf (3, 2) (2, 6) 818))) (.fork (3, 2) (.fork (2, 6) .star (.fork (2, 3) (.leaf (1, 3) (2, 6) 680) (.leaf (1, 3) (2, 6) 578))) (.leaf (1, 3) (3, 2) 680)))

def part1 : Tree :=
  (.fork (1, 3) (.fork (3, 2) (.fork (2, 6) .star (.fork (2, 3) (.leaf (8, 3) (2, 6) 1156) (.leaf (8, 3) (2, 6) 983))) (.leaf (8, 3) (3, 2) 818)) (.fork (3, 2) (.fork (2, 6) .star (.fork (2, 3) (.leaf (1, 3) (2, 6) 578) (.leaf (1, 3) (2, 6) 492))) (.leaf (1, 3) (3, 2) 578)))

def part2 : Tree :=
  (.fork (0, 5) (.fork (8, 3) part0 part1) (.fork (8, 3) (.fork (1, 3) (.fork (3, 2) (.fork (2, 6) (.fork (2, 3) .star (.leaf (0, 5) (2, 3) 1360)) (.leaf (0, 5) (2, 6) 1360)) (.leaf (0, 5) (3, 2) 1360)) (.leaf (0, 5) (1, 3) 1132)) (.leaf (0, 5) (8, 3) 1924)))

def part3 : Tree :=
  (.fork (8, 3) (.fork (1, 3) (.fork (3, 2) (.fork (2, 6) (.fork (2, 3) .star (.leaf (3, 8) (2, 3) 578)) (.leaf (3, 8) (2, 6) 1156)) (.fork (2, 6) (.fork (2, 3) .star (.leaf (3, 8) (2, 3) 492)) (.leaf (3, 2) (2, 6) 695))) (.leaf (3, 8) (1, 3) 962)) (.leaf (3, 8) (8, 3) 1635))

def part4 : Tree :=
  (.fork (0, 5) (.fork (8, 3) (.fork (1, 3) (.fork (3, 2) (.fork (2, 6) (.fork (2, 3) .star (.leaf (0, 8) (2, 3) 818)) (.leaf (0, 8) (2, 6) 1635)) (.leaf (0, 8) (3, 2) 1156)) (.leaf (0, 8) (1, 3) 680)) (.leaf (0, 8) (8, 3) 1156)) (.fork (8, 3) (.fork (1, 3) (.fork (3, 2) (.fork (2, 6) (.fork (2, 3) .star (.leaf (0, 8) (2, 3) 818)) (.leaf (0, 5) (2, 6) 1156)) (.leaf (0, 8) (3, 2) 1156)) (.leaf (0, 8) (1, 3) 680)) (.leaf (0, 8) (8, 3) 1156)))

def part5 : Tree :=
  (.fork (0, 5) (.fork (8, 3) (.fork (1, 3) (.fork (3, 2) (.fork (2, 6) (.fork (2, 3) .star (.leaf (3, 8) (2, 3) 492)) (.leaf (3, 8) (2, 6) 983)) (.leaf (0, 8) (3, 2) 983)) (.leaf (0, 8) (1, 3) 578)) (.leaf (0, 8) (8, 3) 983)) (.leaf (3, 8) (0, 5) 1635))

def part6 : Tree :=
  (.fork (8, 3) (.fork (1, 3) (.fork (3, 2) (.fork (2, 6) (.fork (2, 3) .star (.leaf (8, 0) (2, 3) 1156)) (.leaf (8, 0) (2, 6) 1635)) (.leaf (8, 0) (3, 2) 818)) (.leaf (8, 0) (1, 3) 962)) (.fork (1, 3) (.fork (3, 2) (.fork (2, 6) (.fork (2, 3) .star (.leaf (8, 0) (2, 3) 983)) (.leaf (8, 0) (2, 6) 1390)) (.leaf (8, 0) (3, 2) 695)) (.leaf (8, 0) (1, 3) 818)))

def part7 : Tree :=
  (.fork (8, 0) (.fork (0, 8) (.fork (3, 8) part2 (.fork (0, 5) part3 (.leaf (3, 8) (0, 5) 1924))) (.fork (3, 8) part4 part5)) (.fork (0, 8) (.fork (3, 8) (.fork (0, 5) part6 (.leaf (8, 0) (0, 5) 962)) (.leaf (8, 0) (3, 8) 1156)) (.leaf (8, 0) (0, 8) 1635)))

def part8 : Tree :=
  (.fork (0, 5) (.fork (8, 3) (.fork (1, 3) (.fork (3, 2) .star (.leaf (2, 4) (3, 2) 962)) (.fork (2, 3) (.leaf (2, 4) (1, 3) 566) (.leaf (2, 4) (1, 3) 481))) (.fork (2, 3) (.leaf (2, 4) (8, 3) 1360) (.leaf (2, 4) (8, 3) 1156))) (.leaf (2, 4) (0, 5) 1600))

def part9 : Tree :=
  (.fork (0, 5) (.fork (8, 3) (.fork (1, 3) (.fork (3, 2) (.fork (2, 6) (.fork (2, 3) .star (.leaf (5, 6) (2, 3) 1156)) (.fork (2, 3) .star (.leaf (5, 6) (2, 3) 983))) (.leaf (5, 6) (3, 2) 1156)) (.leaf (5, 6) (1, 3) 1360)) (.leaf (5, 6) (8, 3) 3270)) (.leaf (5, 6) (0, 5) 962))

def part10 : Tree :=
  (.fork (5, 6) (.fork (2, 4) part7 (.fork (8, 0) (.fork (0, 8) (.fork (3, 8) part8 (.leaf (2, 4) (3, 8) 1360)) (.leaf (2, 4) (0, 8) 2720)) (.leaf (2, 4) (8, 0) 1924))) (.fork (2, 4) (.fork (8, 0) (.fork (0, 8) (.fork (3, 8) part9 (.leaf (5, 6) (3, 8) 2312)) (.leaf (5, 6) (0, 8) 2312)) (.leaf (5, 6) (8, 0) 2312)) (.fork (2, 6) (.leaf (5, 6) (2, 4) 962) (.leaf (5, 6) (2, 4) 818))))

def part11 : Tree :=
  (.fork (0, 5) (.fork (8, 3) (.fork (1, 3) (.fork (3, 2) (.fork (2, 6) (.fork (2, 3) .star (.leaf (6, 5) (2, 3) 818)) (.leaf (6, 5) (2, 6) 818)) (.leaf (6, 5) (3, 2) 1156)) (.leaf (6, 5) (1, 3) 962)) (.leaf (6, 5) (8, 3) 2312)) (.fork (8, 3) (.fork (1, 3) (.fork (3, 2) (.fork (2, 6) (.fork (2, 3) .star (.leaf (6, 5) (2, 3) 818)) (.leaf (6, 5) (2, 6) 818)) (.leaf (6, 5) (3, 2) 1156)) (.leaf (6, 5) (1, 3) 962)) (.leaf (0, 5) (8, 3) 1635)))

def part12 : Tree :=
  (.fork (5, 6) (.fork (2, 4) (.fork (8, 0) (.fork (0, 8) (.fork (3, 8) part11 (.leaf (6, 5) (3, 8) 2312)) (.fork (0, 5) (.leaf (6, 5) (0, 8) 1635) (.leaf (6, 5) (0, 8) 1635))) (.leaf (6, 5) (8, 0) 1635)) (.leaf (6, 5) (2, 4) 1360)) (.leaf (6, 5) (5, 6) 1156))

def part13 : Tree :=
  (.fork (8, 3) (.fork (1, 3) (.fork (3, 2) (.fork (2, 6) (.fork (2, 3) .star (.leaf (6, 2) (2, 3) 578)) (.leaf (6, 2) (2, 6) 818)) (.fork (2, 6) (.fork (2, 3) .star (.leaf (6, 2) (2, 3) 492)) (.leaf (6, 2) (2, 6) 695))) (.leaf (6, 2) (1, 3) 962)) (.leaf (6, 2) (8, 3) 2312))

def part14 : Tree :=
  (.fork (2, 4) (.fork (8, 0) (.fork (0, 8) (.fork (3, 8) (.fork (0, 5) part13 (.leaf (6, 2) (0, 5) 1924)) (.fork (3, 2) (.leaf (6, 2) (3, 8) 1156) (.leaf (6, 2) (3, 8) 983))) (.leaf (6, 2) (0, 8) 3270)) (.leaf (6, 2) (8, 0) 2312)) (.leaf (6, 2) (2, 4) 1360))

def part15 : Tree :=
  (.fork (0, 5) (.fork (8, 3) (.fork (1, 3) (.fork (3, 2) (.fork (2, 6) (.fork (2, 3) .star (.leaf (6, 2) (2, 3) 492)) (.leaf (6, 2) (2, 6) 695)) (.leaf (6, 5) (3, 2) 983)) (.leaf (6, 2) (1, 3) 818)) (.leaf (6, 2) (8, 3) 1966)) (.leaf (6, 2) (0, 5) 1635))

def part16 : Tree :=
  (.fork (5, 6) (.fork (2, 4) (.fork (8, 0) (.fork (0, 8) (.fork (3, 8) part15 (.fork (3, 2) (.leaf (6, 2) (3, 8) 983) (.leaf (6, 2) (3, 8) 836))) (.leaf (6, 2) (0, 8) 2780)) (.leaf (6, 5) (8, 0) 1390)) (.leaf (6, 2) (2, 4) 1156)) (.leaf (6, 2) (5, 6) 983))

def tree : Tree :=
  (.fork (6, 2) (.fork (6, 5) part10 part12) (.fork (6, 5) (.fork (5, 6) part14 (.leaf (6, 2) (5, 6) 1156)) part16))

theorem checked : tree.check 2 (new (k:=2) ((0:Fin 2),(2:Fin 3))) (occupied (new (k:=2) ((0:Fin 2),(2:Fin 3)))) ∅ ∅=true := by decide +kernel

theorem total : tree.price=134447 := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Grouped.SD02
