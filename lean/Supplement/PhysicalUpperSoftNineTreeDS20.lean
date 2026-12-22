module

public import Supplement.PhysicalUpperSoftNineTree

/-! The disjoint two-witness tree and exact rational price for the DS20 channel. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Grouped.DS20
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

def part0 : Tree :=
  (.fork (7, 5) (.fork (6, 4) .star (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (6, 4) (8, 0) 440)) (.fork (8, 0) .star (.leaf (6, 4) (8, 0) 440))) (.fork (8, 4) (.leaf (6, 4) (8, 3) 566) (.leaf (6, 4) (8, 3) 566)))) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (7, 5) (8, 0) 440)) (.leaf (7, 5) (8, 4) 566)) (.leaf (7, 5) (8, 3) 800)) (.leaf (7, 5) (6, 4) 566)))

def part1 : Tree :=
  (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (6, 5) (8, 0) 440)) (.leaf (6, 5) (8, 4) 566)) (.leaf (6, 5) (8, 3) 800)) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (6, 5) (8, 0) 440)) (.leaf (6, 5) (8, 4) 566)) (.leaf (6, 5) (8, 3) 800)))

def part2 : Tree :=
  (.fork (6, 5) (.fork (7, 5) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (1, 8) (8, 0) 242)) (.leaf (1, 8) (8, 4) 440)) (.leaf (1, 8) (8, 3) 623)) (.leaf (1, 8) (6, 4) 440)) (.leaf (1, 8) (7, 5) 440)) (.leaf (1, 8) (6, 5) 623))

def part3 : Tree :=
  (.fork (6, 5) (.fork (7, 5) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (1, 6) (8, 0) 343)) (.leaf (1, 6) (8, 4) 440)) (.leaf (1, 6) (8, 3) 623)) (.leaf (1, 6) (6, 4) 440)) (.leaf (1, 6) (7, 5) 440)) (.leaf (1, 6) (6, 5) 623))

def part4 : Tree :=
  (.fork (6, 5) (.fork (7, 5) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (1, 8) (8, 0) 134)) (.leaf (1, 6) (8, 4) 242)) (.leaf (1, 6) (8, 3) 343)) (.leaf (1, 6) (6, 4) 242)) (.leaf (1, 6) (7, 5) 242)) (.leaf (1, 6) (6, 5) 343))

def part5 : Tree :=
  (.fork (1, 6) (.fork (1, 8) (.fork (6, 5) part0 (.fork (7, 5) part1 (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (6, 5) (8, 0) 440)) (.leaf (6, 5) (8, 4) 566)) (.leaf (6, 5) (8, 3) 800)) (.leaf (7, 5) (6, 4) 566)))) part2) (.fork (1, 8) part3 part4))

def part6 : Tree :=
  (.fork (1, 6) (.fork (1, 8) (.fork (6, 5) (.fork (7, 5) (.fork (6, 4) .star (.fork (8, 4) (.leaf (8, 1) (6, 4) 880) (.leaf (8, 1) (6, 4) 880))) (.leaf (8, 1) (7, 5) 1245)) (.leaf (8, 1) (6, 5) 2490)) (.leaf (8, 1) (1, 8) 685)) (.leaf (8, 1) (1, 6) 968))

def part7 : Tree :=
  (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (6, 2) (8, 0) 484)) (.leaf (6, 2) (8, 4) 623)) (.leaf (6, 2) (8, 3) 880)) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (6, 4) (8, 0) 242)) (.leaf (6, 2) (8, 4) 623)) (.fork (8, 4) (.leaf (6, 4) (8, 3) 312) (.leaf (6, 4) (8, 3) 312))))

def part8 : Tree :=
  (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (6, 5) (8, 0) 242)) (.leaf (6, 5) (8, 4) 312)) (.leaf (6, 5) (8, 3) 440)) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (6, 5) (8, 0) 242)) (.leaf (6, 5) (8, 4) 312)) (.leaf (6, 5) (8, 3) 440)))

def part9 : Tree :=
  (.fork (6, 2) (.fork (8, 1) part5 part6) (.fork (8, 1) (.fork (1, 6) (.fork (1, 8) (.fork (6, 5) (.fork (7, 5) part7 (.leaf (6, 2) (7, 5) 623)) (.fork (7, 5) part8 (.leaf (6, 2) (7, 5) 623))) (.leaf (6, 2) (1, 8) 685)) (.leaf (6, 2) (1, 6) 685)) (.leaf (6, 2) (8, 1) 2738)))

def part10 : Tree :=
  (.fork (7, 5) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) .star (.fork (8, 0) (.leaf (7, 0) (8, 4) 440) (.leaf (7, 0) (8, 4) 242))) (.fork (8, 0) (.leaf (7, 0) (8, 3) 623) (.leaf (7, 0) (8, 3) 343))) (.leaf (7, 0) (6, 4) 880)) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (7, 5) (8, 0) 242)) (.leaf (7, 5) (8, 4) 312)) (.leaf (7, 5) (8, 3) 440)) (.leaf (7, 5) (6, 4) 312)))

def part11 : Tree :=
  (.fork (8, 1) (.fork (1, 6) (.fork (1, 8) (.fork (6, 5) part10 (.fork (7, 5) (.leaf (7, 0) (6, 5) 880) (.leaf (7, 0) (6, 5) 880))) (.leaf (7, 0) (1, 8) 685)) (.leaf (7, 0) (1, 6) 1369)) (.fork (8, 0) (.leaf (7, 0) (8, 1) 1369) (.leaf (7, 0) (8, 1) 753)))

def part12 : Tree :=
  (.fork (6, 5) (.fork (7, 5) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (0, 7) (8, 0) 242)) (.leaf (0, 7) (8, 4) 440)) (.leaf (0, 7) (8, 3) 623)) (.leaf (0, 7) (6, 4) 623)) (.leaf (0, 7) (7, 5) 312)) (.leaf (0, 7) (6, 5) 880))

def part13 : Tree :=
  (.fork (0, 7) (.fork (7, 0) part9 (.fork (6, 2) part11 (.leaf (7, 0) (6, 2) 1936))) (.fork (7, 0) (.fork (6, 2) (.fork (8, 1) (.fork (1, 6) (.fork (1, 8) part12 (.leaf (0, 7) (1, 8) 484)) (.leaf (0, 7) (1, 6) 685)) (.leaf (0, 7) (8, 1) 968)) (.leaf (0, 7) (6, 2) 685)) (.leaf (0, 7) (7, 0) 484)))

def part14 : Tree :=
  (.fork (7, 5) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (7, 2) (8, 0) 484)) (.leaf (7, 2) (8, 4) 623)) (.leaf (7, 2) (8, 3) 880)) (.leaf (7, 2) (6, 4) 623)) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (7, 5) (8, 0) 242)) (.leaf (7, 5) (8, 4) 312)) (.leaf (7, 5) (8, 3) 440)) (.leaf (7, 5) (6, 4) 312)))

def part15 : Tree :=
  (.fork (6, 5) (.fork (7, 5) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (7, 2) (8, 0) 267)) (.leaf (7, 2) (8, 4) 343)) (.leaf (7, 2) (8, 3) 484)) (.leaf (7, 2) (6, 4) 343)) (.leaf (6, 2) (7, 5) 343)) (.fork (7, 5) (.leaf (7, 2) (6, 5) 343) (.leaf (7, 2) (6, 5) 685)))

def part16 : Tree :=
  (.fork (6, 2) (.fork (8, 1) (.fork (1, 6) (.fork (1, 8) (.fork (6, 5) part14 (.fork (7, 5) (.leaf (7, 2) (6, 5) 623) (.leaf (7, 2) (6, 5) 623))) (.leaf (7, 2) (1, 8) 685)) (.leaf (7, 2) (1, 6) 685)) (.leaf (7, 2) (8, 1) 1936)) (.fork (8, 1) (.fork (1, 6) (.fork (1, 8) part15 (.leaf (7, 2) (1, 8) 377)) (.leaf (7, 2) (1, 6) 377)) (.leaf (7, 2) (8, 1) 1065)))

def part17 : Tree :=
  (.fork (7, 5) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (7, 2) (8, 0) 267)) (.leaf (7, 2) (8, 4) 343)) (.leaf (7, 2) (8, 3) 484)) (.leaf (7, 2) (6, 4) 343)) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (7, 5) (8, 0) 134)) (.leaf (7, 5) (8, 4) 172)) (.leaf (7, 5) (8, 3) 242)) (.leaf (7, 5) (6, 4) 172)))

def part18 : Tree :=
  (.fork (6, 2) (.fork (8, 1) (.fork (1, 6) (.fork (1, 8) (.fork (6, 5) part17 (.fork (7, 5) (.leaf (7, 2) (6, 5) 343) (.leaf (7, 2) (6, 5) 343))) (.leaf (7, 2) (1, 8) 377)) (.leaf (7, 2) (1, 6) 377)) (.leaf (7, 2) (8, 1) 1065)) (.leaf (7, 0) (6, 2) 1065))

def part19 : Tree :=
  (.fork (7, 5) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (7, 3) (8, 0) 440)) (.leaf (7, 3) (8, 4) 566)) (.fork (8, 4) (.fork (8, 0) .star (.leaf (7, 3) (8, 0) 440)) (.leaf (7, 3) (8, 4) 566))) (.leaf (7, 3) (6, 4) 800)) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (7, 3) (8, 0) 440)) (.leaf (7, 3) (8, 4) 566)) (.leaf (7, 5) (8, 3) 800)) (.leaf (7, 5) (6, 4) 566)))

def part20 : Tree :=
  (.fork (8, 1) (.fork (1, 6) (.fork (1, 8) (.fork (6, 5) part19 (.fork (7, 5) (.leaf (7, 3) (6, 5) 800) (.leaf (7, 3) (6, 5) 800))) (.leaf (7, 3) (1, 8) 880)) (.leaf (7, 3) (1, 6) 1245)) (.fork (8, 3) (.leaf (7, 3) (8, 1) 1245) (.leaf (7, 3) (8, 1) 1245)))

def part21 : Tree :=
  (.fork (7, 5) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (7, 3) (8, 0) 242)) (.leaf (7, 3) (8, 4) 312)) (.fork (8, 0) (.leaf (7, 0) (8, 3) 623) (.leaf (7, 0) (8, 3) 685))) (.leaf (7, 3) (6, 4) 440)) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (7, 3) (8, 0) 242)) (.leaf (7, 3) (8, 4) 312)) (.leaf (7, 5) (8, 3) 440)) (.leaf (7, 5) (6, 4) 312)))

def part22 : Tree :=
  (.fork (8, 1) (.fork (1, 6) (.fork (1, 8) (.fork (6, 5) part21 (.fork (7, 5) (.leaf (7, 3) (6, 5) 440) (.leaf (7, 3) (6, 5) 440))) (.leaf (7, 3) (1, 8) 484)) (.leaf (7, 3) (1, 6) 685)) (.fork (8, 3) (.leaf (7, 3) (8, 1) 685) (.leaf (7, 3) (8, 1) 685)))

def part23 : Tree :=
  (.fork (7, 5) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (7, 3) (8, 0) 242)) (.leaf (7, 3) (8, 4) 312)) (.leaf (7, 2) (8, 3) 880)) (.leaf (7, 3) (6, 4) 440)) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (7, 3) (8, 0) 242)) (.leaf (7, 3) (8, 4) 312)) (.leaf (7, 5) (8, 3) 440)) (.leaf (7, 5) (6, 4) 312)))

def part24 : Tree :=
  (.fork (8, 1) (.fork (1, 6) (.fork (1, 8) (.fork (6, 5) part23 (.fork (7, 5) (.leaf (7, 3) (6, 5) 440) (.leaf (7, 3) (6, 5) 440))) (.leaf (7, 3) (1, 8) 484)) (.leaf (7, 3) (1, 6) 685)) (.fork (8, 3) (.leaf (7, 3) (8, 1) 685) (.leaf (7, 3) (8, 1) 685)))

def part25 : Tree :=
  (.fork (7, 5) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (7, 3) (8, 0) 134)) (.leaf (7, 3) (8, 4) 172)) (.leaf (7, 2) (8, 3) 484)) (.leaf (7, 3) (6, 4) 242)) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (7, 3) (8, 0) 134)) (.leaf (7, 3) (8, 4) 172)) (.leaf (7, 5) (8, 3) 242)) (.leaf (7, 5) (6, 4) 172)))

def part26 : Tree :=
  (.fork (8, 1) (.fork (1, 6) (.fork (1, 8) (.fork (6, 5) part25 (.fork (7, 5) (.leaf (7, 3) (6, 5) 242) (.leaf (7, 3) (6, 5) 242))) (.leaf (7, 3) (1, 8) 267)) (.leaf (7, 3) (1, 6) 377)) (.fork (8, 3) (.leaf (7, 3) (8, 1) 377) (.leaf (7, 3) (8, 1) 377)))

def part27 : Tree :=
  (.fork (7, 2) (.fork (0, 7) (.fork (7, 0) (.fork (6, 2) part20 (.leaf (7, 3) (6, 2) 1760)) (.fork (6, 2) part22 (.leaf (7, 3) (6, 2) 968))) (.leaf (7, 3) (0, 7) 880)) (.fork (0, 7) (.fork (7, 0) (.fork (6, 2) part24 (.leaf (7, 3) (6, 2) 968)) (.fork (6, 2) part26 (.leaf (7, 3) (6, 2) 533))) (.leaf (7, 3) (0, 7) 484)))

def part28 : Tree :=
  (.fork (6, 5) (.fork (7, 5) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (0, 8) (8, 0) 242)) (.leaf (0, 8) (8, 4) 440)) (.leaf (0, 8) (8, 3) 623)) (.leaf (0, 8) (6, 4) 623)) (.leaf (0, 8) (7, 5) 312)) (.leaf (0, 8) (6, 5) 880))

def part29 : Tree :=
  (.fork (6, 5) (.fork (7, 5) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (0, 8) (8, 0) 134)) (.leaf (0, 8) (8, 4) 242)) (.leaf (0, 8) (8, 3) 343)) (.leaf (1, 8) (6, 4) 242)) (.leaf (0, 8) (7, 5) 172)) (.leaf (1, 8) (6, 5) 343))

def part30 : Tree :=
  (.fork (6, 5) (.fork (7, 5) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (0, 8) (8, 0) 134)) (.leaf (0, 8) (8, 4) 242)) (.leaf (0, 8) (8, 3) 343)) (.leaf (0, 8) (6, 4) 343)) (.leaf (0, 8) (7, 5) 172)) (.leaf (0, 8) (6, 5) 484))

def part31 : Tree :=
  (.fork (0, 7) (.fork (7, 0) (.fork (6, 2) (.fork (8, 1) (.fork (1, 6) (.fork (1, 8) part28 part29) (.fork (1, 8) (.leaf (0, 8) (1, 6) 484) (.leaf (0, 8) (1, 6) 267))) (.leaf (0, 8) (8, 1) 968)) (.leaf (0, 8) (6, 2) 1369)) (.leaf (0, 8) (7, 0) 685)) (.fork (7, 0) (.fork (6, 2) (.fork (8, 1) (.fork (1, 6) (.fork (1, 8) part30 (.leaf (0, 7) (1, 8) 267)) (.leaf (0, 7) (1, 6) 377)) (.leaf (0, 8) (8, 1) 533)) (.leaf (0, 7) (6, 2) 377)) (.leaf (0, 7) (7, 0) 267)))

def part32 : Tree :=
  (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (6, 1) (8, 0) 484)) (.leaf (6, 1) (8, 4) 623)) (.leaf (6, 1) (8, 3) 880)) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (6, 4) (8, 0) 242)) (.leaf (6, 1) (8, 4) 623)) (.fork (8, 4) (.leaf (6, 4) (8, 3) 312) (.leaf (6, 4) (8, 3) 312))))

def part33 : Tree :=
  (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (6, 5) (8, 0) 242)) (.leaf (6, 5) (8, 4) 312)) (.leaf (6, 5) (8, 3) 440)) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (6, 5) (8, 0) 242)) (.leaf (6, 5) (8, 4) 312)) (.leaf (6, 5) (8, 3) 440)))

def part34 : Tree :=
  (.fork (7, 5) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (6, 1) (8, 0) 267)) (.leaf (6, 1) (8, 4) 343)) (.leaf (6, 1) (8, 3) 484)) (.fork (8, 4) (.leaf (8, 1) (6, 4) 484) (.leaf (8, 1) (6, 4) 968))) (.leaf (6, 1) (7, 5) 343))

def part35 : Tree :=
  (.fork (8, 1) (.fork (1, 6) (.fork (1, 8) (.fork (6, 5) (.fork (7, 5) part32 (.leaf (6, 1) (7, 5) 623)) (.fork (7, 5) part33 (.leaf (6, 1) (7, 5) 623))) (.leaf (6, 1) (1, 8) 484)) (.leaf (6, 1) (1, 6) 685)) (.fork (1, 6) (.fork (1, 8) (.fork (6, 5) part34 (.leaf (8, 1) (6, 5) 1369)) (.leaf (6, 1) (1, 8) 267)) (.leaf (6, 1) (1, 6) 377)))

def part36 : Tree :=
  (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (6, 1) (8, 0) 267)) (.leaf (6, 1) (8, 4) 343)) (.leaf (6, 1) (8, 3) 484)) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (6, 4) (8, 0) 134)) (.leaf (6, 1) (8, 4) 343)) (.fork (8, 4) (.leaf (6, 4) (8, 3) 172) (.leaf (6, 4) (8, 3) 172))))

def part37 : Tree :=
  (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (6, 5) (8, 0) 134)) (.leaf (6, 5) (8, 4) 172)) (.leaf (6, 5) (8, 3) 242)) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (6, 5) (8, 0) 134)) (.leaf (6, 5) (8, 4) 172)) (.leaf (6, 5) (8, 3) 242)))

def part38 : Tree :=
  (.fork (6, 2) part35 (.fork (8, 1) (.fork (1, 6) (.fork (1, 8) (.fork (6, 5) (.fork (7, 5) part36 (.leaf (6, 1) (7, 5) 343)) (.fork (7, 5) part37 (.leaf (6, 1) (7, 5) 343))) (.leaf (6, 1) (1, 8) 267)) (.leaf (6, 1) (1, 6) 377)) (.leaf (6, 2) (8, 1) 1506)))

def part39 : Tree :=
  (.fork (0, 8) (.fork (7, 3) (.fork (7, 2) (.fork (0, 7) (.fork (7, 0) part38 (.leaf (6, 1) (7, 0) 3872)) (.leaf (6, 1) (0, 7) 1936)) (.fork (6, 2) (.leaf (6, 1) (7, 2) 2738) (.leaf (6, 1) (7, 2) 1506))) (.leaf (6, 1) (7, 3) 7040)) (.leaf (6, 1) (0, 8) 2738))

def part40 : Tree :=
  (.fork (6, 5) (.fork (7, 5) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (2, 6) (8, 0) 484)) (.leaf (2, 6) (8, 4) 623)) (.leaf (2, 6) (8, 3) 880)) (.leaf (2, 6) (6, 4) 440)) (.leaf (2, 6) (7, 5) 312)) (.leaf (2, 6) (6, 5) 623))

def part41 : Tree :=
  (.fork (6, 5) (.fork (7, 5) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (1, 6) (8, 0) 189)) (.leaf (1, 6) (8, 4) 242)) (.leaf (1, 6) (8, 3) 343)) (.leaf (2, 6) (6, 4) 242)) (.leaf (2, 6) (7, 5) 172)) (.leaf (2, 6) (6, 5) 343))

def part42 : Tree :=
  (.fork (0, 7) (.fork (7, 0) (.fork (6, 2) (.fork (8, 1) (.fork (1, 6) (.fork (1, 8) part40 (.leaf (2, 6) (1, 8) 484)) (.fork (1, 8) part41 (.leaf (2, 6) (1, 8) 267))) (.leaf (2, 6) (8, 1) 1369)) (.leaf (2, 6) (6, 2) 685)) (.leaf (2, 6) (7, 0) 968)) (.leaf (2, 6) (0, 7) 685))

def part43 : Tree :=
  (.fork (2, 6) (.fork (6, 1) (.fork (0, 8) (.fork (7, 3) (.fork (7, 2) part13 (.fork (0, 7) (.fork (7, 0) part16 part18) (.leaf (7, 2) (0, 7) 685))) part27) (.fork (7, 3) (.fork (7, 2) part31 (.leaf (0, 8) (7, 2) 1936)) (.leaf (0, 8) (7, 3) 2490))) part39) (.fork (6, 1) (.fork (0, 8) (.fork (7, 3) (.fork (7, 2) part42 (.leaf (2, 6) (7, 2) 968)) (.leaf (2, 6) (7, 3) 1760)) (.leaf (2, 6) (0, 8) 1369)) (.leaf (2, 6) (6, 1) 1369)))

def part44 : Tree :=
  (.fork (6, 5) (.fork (7, 5) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (2, 7) (8, 0) 343)) (.leaf (2, 7) (8, 4) 623)) (.leaf (2, 7) (8, 3) 880)) (.leaf (2, 7) (6, 4) 440)) (.leaf (2, 7) (7, 5) 312)) (.leaf (2, 7) (6, 5) 623))

def part45 : Tree :=
  (.fork (6, 5) (.fork (7, 5) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (0, 7) (8, 0) 134)) (.leaf (0, 7) (8, 4) 242)) (.leaf (0, 7) (8, 3) 343)) (.leaf (2, 7) (6, 4) 242)) (.leaf (2, 7) (7, 5) 172)) (.leaf (2, 7) (6, 5) 343))

def part46 : Tree :=
  (.fork (0, 7) (.fork (7, 0) (.fork (6, 2) (.fork (8, 1) (.fork (1, 6) (.fork (1, 8) part44 (.leaf (2, 7) (1, 8) 484)) (.leaf (2, 7) (1, 6) 685)) (.leaf (2, 7) (8, 1) 1369)) (.leaf (2, 7) (6, 2) 484)) (.leaf (2, 7) (7, 0) 484)) (.fork (7, 0) (.fork (6, 2) (.fork (8, 1) (.fork (1, 6) (.fork (1, 8) part45 (.leaf (2, 7) (1, 8) 267)) (.leaf (2, 7) (1, 6) 377)) (.leaf (0, 7) (8, 1) 533)) (.leaf (2, 7) (6, 2) 267)) (.leaf (2, 7) (7, 0) 267)))

def part47 : Tree :=
  (.fork (6, 5) (.fork (7, 5) (.fork (6, 4) (.fork (8, 3) (.fork (8, 4) (.fork (8, 0) .star (.leaf (2, 7) (8, 0) 189)) (.leaf (2, 7) (8, 4) 343)) (.leaf (2, 7) (8, 3) 484)) (.leaf (2, 7) (6, 4) 242)) (.leaf (2, 7) (7, 5) 172)) (.leaf (2, 7) (6, 5) 343))

def part48 : Tree :=
  (.fork (0, 7) (.fork (7, 0) (.fork (6, 2) (.fork (8, 1) (.fork (1, 6) (.fork (1, 8) part47 (.leaf (2, 7) (1, 8) 267)) (.leaf (2, 7) (1, 6) 377)) (.leaf (2, 7) (8, 1) 753)) (.leaf (2, 7) (6, 2) 267)) (.leaf (2, 7) (7, 0) 267)) (.leaf (2, 6) (0, 7) 377))

def part49 : Tree :=
  (.fork (2, 6) (.fork (6, 1) (.fork (0, 8) (.fork (7, 3) (.fork (7, 2) part46 (.leaf (2, 7) (7, 2) 968)) (.leaf (2, 7) (7, 3) 1760)) (.fork (0, 7) (.leaf (2, 7) (0, 8) 685) (.leaf (2, 7) (0, 8) 377))) (.leaf (2, 7) (6, 1) 1936)) (.fork (6, 1) (.fork (0, 8) (.fork (7, 3) (.fork (7, 2) part48 (.leaf (2, 7) (7, 2) 533)) (.leaf (2, 7) (7, 3) 968)) (.fork (0, 7) (.leaf (2, 7) (0, 8) 377) (.leaf (2, 7) (0, 8) 208))) (.leaf (2, 6) (6, 1) 753)))

def tree : Tree :=
  (.fork (2, 7) part43 part49)

theorem checked : tree.check 1 (new (k:=1) ((2:Fin 3),(0:Fin 2))) (occupied (new (k:=1) ((2:Fin 3),(0:Fin 2)))) ∅ ∅=true := by decide +kernel

theorem total : tree.price=199657 := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Grouped.DS20
