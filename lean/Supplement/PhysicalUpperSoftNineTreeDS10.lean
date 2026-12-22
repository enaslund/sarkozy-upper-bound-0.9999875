module

public import Supplement.PhysicalUpperSoftNineTree

/-! The disjoint two-witness tree and exact rational price for the DS10 channel. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Grouped.DS10
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

def part0 : Tree :=
  (.fork (5, 0) (.fork (2, 7) .star (.fork (4, 2) (.fork (4, 0) .star (.leaf (2, 7) (4, 0) 312)) (.leaf (2, 7) (4, 2) 440))) (.fork (2, 7) (.fork (4, 2) .star (.fork (4, 0) (.leaf (5, 0) (4, 2) 400) (.leaf (5, 0) (4, 2) 400))) (.leaf (5, 0) (2, 7) 440)))

def part1 : Tree :=
  (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) .star (.fork (4, 0) (.leaf (7, 0) (4, 2) 440) (.leaf (7, 0) (4, 2) 440))) (.leaf (7, 0) (2, 7) 343)) (.fork (2, 7) (.fork (4, 2) .star (.fork (4, 0) (.leaf (5, 0) (4, 2) 220) (.leaf (5, 0) (4, 2) 220))) (.leaf (5, 0) (2, 7) 242)))

def part2 : Tree :=
  (.fork (7, 0) (.fork (1, 8) part0 (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (1, 8) (4, 0) 312)) (.leaf (1, 8) (4, 2) 623)) (.leaf (1, 8) (2, 7) 484)) (.leaf (1, 8) (5, 0) 440))) (.fork (1, 8) part1 (.leaf (7, 0) (1, 8) 685)))

def part3 : Tree :=
  (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (1, 6) (4, 0) 440)) (.leaf (1, 6) (4, 2) 440)) (.leaf (1, 6) (2, 7) 484)) (.leaf (1, 6) (5, 0) 623)) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (1, 8) (4, 0) 172)) (.leaf (1, 6) (4, 2) 242)) (.leaf (1, 6) (2, 7) 267)) (.leaf (1, 8) (5, 0) 242)))

def part4 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (6, 2) (4, 0) 440)) (.fork (4, 0) .star (.leaf (6, 2) (4, 0) 440))) (.leaf (6, 2) (2, 7) 343)) (.leaf (6, 2) (5, 0) 880)) (.leaf (6, 2) (1, 8) 484)) (.leaf (6, 2) (7, 0) 1369))

def part5 : Tree :=
  (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (5, 1) (4, 0) 400)) (.leaf (5, 1) (4, 2) 566)) (.leaf (5, 1) (2, 7) 440)) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (5, 1) (4, 0) 400)) (.leaf (5, 1) (4, 2) 566)) (.leaf (5, 1) (2, 7) 440)))

def part6 : Tree :=
  (.fork (5, 1) (.fork (6, 2) (.fork (1, 6) part2 (.fork (7, 0) part3 (.leaf (1, 6) (7, 0) 1369))) (.fork (1, 6) part4 (.leaf (6, 2) (1, 6) 484))) (.fork (6, 2) (.fork (1, 6) (.fork (7, 0) (.fork (1, 8) part5 (.leaf (5, 1) (1, 8) 440)) (.fork (5, 0) (.leaf (5, 1) (7, 0) 623) (.leaf (5, 1) (7, 0) 623))) (.leaf (5, 1) (1, 6) 623)) (.leaf (5, 1) (6, 2) 880)))

def part7 : Tree :=
  (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) .star (.fork (4, 0) (.leaf (8, 0) (4, 2) 440) (.leaf (8, 0) (4, 2) 440))) (.leaf (8, 0) (2, 7) 484)) (.fork (2, 7) (.fork (4, 2) .star (.fork (4, 0) (.leaf (5, 0) (4, 2) 220) (.leaf (5, 0) (4, 2) 220))) (.leaf (5, 0) (2, 7) 242)))

def part8 : Tree :=
  (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) .star (.fork (4, 0) (.leaf (8, 0) (4, 2) 242) (.leaf (8, 0) (4, 2) 242))) (.leaf (7, 0) (2, 7) 189)) (.fork (2, 7) (.fork (4, 2) .star (.fork (4, 0) (.leaf (5, 0) (4, 2) 121) (.leaf (5, 0) (4, 2) 121))) (.leaf (5, 0) (2, 7) 134)))

def part9 : Tree :=
  (.fork (5, 1) (.fork (6, 2) (.fork (1, 6) (.fork (7, 0) (.fork (1, 8) part7 (.leaf (8, 0) (1, 8) 484)) (.fork (1, 8) part8 (.leaf (8, 0) (1, 8) 267))) (.leaf (8, 0) (1, 6) 1369)) (.leaf (8, 0) (6, 2) 1936)) (.fork (5, 0) (.leaf (8, 0) (5, 1) 880) (.leaf (8, 0) (5, 1) 880)))

def part10 : Tree :=
  (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (0, 8) (4, 0) 312)) (.leaf (0, 8) (4, 2) 623)) (.leaf (0, 8) (2, 7) 484)) (.leaf (0, 8) (5, 0) 440)) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (0, 8) (4, 0) 172)) (.leaf (0, 8) (4, 2) 343)) (.leaf (0, 8) (2, 7) 267)) (.leaf (0, 8) (5, 0) 242)))

def part11 : Tree :=
  (.fork (8, 0) (.fork (5, 1) (.fork (6, 2) (.fork (1, 6) (.fork (7, 0) part10 (.leaf (0, 8) (7, 0) 685)) (.fork (1, 8) (.leaf (0, 8) (1, 6) 484) (.leaf (0, 8) (1, 6) 267))) (.leaf (0, 8) (6, 2) 968)) (.leaf (0, 8) (5, 1) 623)) (.leaf (0, 8) (8, 0) 968))

def part12 : Tree :=
  (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (2, 6) (4, 0) 440)) (.leaf (2, 6) (4, 2) 440)) (.fork (4, 2) (.fork (4, 0) .star (.leaf (2, 7) (4, 0) 172)) (.leaf (2, 6) (4, 2) 242))) (.leaf (2, 6) (5, 0) 880)) (.leaf (2, 6) (1, 8) 685))

def part13 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (2, 6) (4, 0) 242)) (.leaf (2, 6) (4, 2) 242)) (.leaf (1, 6) (2, 7) 267)) (.leaf (1, 6) (5, 0) 343)) (.leaf (2, 6) (1, 8) 377)) (.leaf (2, 6) (7, 0) 533))

def part14 : Tree :=
  (.fork (2, 6) (.fork (0, 8) (.fork (8, 0) part6 part9) part11) (.fork (0, 8) (.fork (8, 0) (.fork (5, 1) (.fork (6, 2) (.fork (1, 6) (.fork (7, 0) part12 (.leaf (2, 6) (7, 0) 968)) part13) (.leaf (2, 6) (6, 2) 685)) (.leaf (2, 6) (5, 1) 880)) (.leaf (2, 6) (8, 0) 2738)) (.leaf (2, 6) (0, 8) 1369)))

def part15 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (3, 2) (4, 0) 400)) (.fork (4, 0) .star (.leaf (3, 2) (4, 0) 400))) (.leaf (3, 2) (2, 7) 440)) (.leaf (3, 2) (5, 0) 800)) (.leaf (3, 2) (1, 8) 623)) (.leaf (3, 2) (7, 0) 1245))

def part16 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (3, 2) (4, 0) 220)) (.fork (4, 0) .star (.leaf (3, 2) (4, 0) 220))) (.leaf (3, 2) (2, 7) 242)) (.leaf (3, 2) (5, 0) 440)) (.leaf (3, 2) (1, 8) 343)) (.leaf (3, 2) (7, 0) 685))

def part17 : Tree :=
  (.fork (2, 6) (.fork (0, 8) (.fork (8, 0) (.fork (5, 1) (.fork (6, 2) (.fork (1, 6) part15 (.leaf (3, 2) (1, 6) 623)) (.fork (1, 6) part16 (.leaf (3, 2) (1, 6) 343))) (.leaf (3, 2) (5, 1) 1132)) (.leaf (3, 2) (8, 0) 2490)) (.leaf (3, 2) (0, 8) 1245)) (.leaf (3, 2) (2, 6) 1245))

def part18 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (8, 1) (4, 0) 440)) (.leaf (8, 1) (4, 2) 623)) (.leaf (8, 1) (2, 7) 484)) (.leaf (8, 1) (5, 0) 623)) (.leaf (8, 1) (1, 8) 242)) (.leaf (8, 1) (7, 0) 968))

def part19 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (5, 1) (4, 0) 220)) (.leaf (5, 1) (4, 2) 312)) (.leaf (5, 1) (2, 7) 242)) (.leaf (8, 1) (5, 0) 623)) (.leaf (8, 1) (1, 8) 242)) (.fork (5, 0) (.leaf (5, 1) (7, 0) 343) (.leaf (5, 1) (7, 0) 343)))

def part20 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (8, 1) (4, 0) 242)) (.leaf (8, 1) (4, 2) 343)) (.leaf (8, 1) (2, 7) 267)) (.leaf (8, 1) (5, 0) 343)) (.leaf (8, 1) (1, 8) 134)) (.leaf (8, 1) (7, 0) 533))

def part21 : Tree :=
  (.fork (8, 0) (.fork (5, 1) (.fork (6, 2) (.fork (1, 6) part18 (.leaf (8, 1) (1, 6) 343)) (.leaf (8, 1) (6, 2) 685)) (.fork (6, 2) (.fork (1, 6) part19 (.leaf (8, 1) (1, 6) 343)) (.leaf (5, 1) (6, 2) 484))) (.fork (5, 1) (.fork (6, 2) (.fork (1, 6) part20 (.leaf (8, 1) (1, 6) 189)) (.leaf (8, 1) (6, 2) 377)) (.fork (5, 0) (.leaf (8, 0) (5, 1) 484) (.leaf (8, 0) (5, 1) 968))))

def part22 : Tree :=
  (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (0, 7) (4, 0) 312)) (.leaf (0, 7) (4, 2) 440)) (.fork (4, 2) (.fork (4, 0) .star (.leaf (0, 7) (4, 0) 172)) (.leaf (0, 7) (4, 2) 242))) (.leaf (0, 7) (5, 0) 623)) (.leaf (0, 7) (1, 8) 685))

def part23 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (0, 7) (4, 0) 172)) (.leaf (0, 7) (4, 2) 242)) (.leaf (0, 8) (2, 7) 267)) (.leaf (0, 8) (5, 0) 242)) (.leaf (0, 7) (1, 8) 377)) (.leaf (0, 7) (7, 0) 377))

def part24 : Tree :=
  (.fork (0, 8) (.fork (8, 0) (.fork (5, 1) (.fork (6, 2) (.fork (1, 6) (.fork (7, 0) part22 (.leaf (0, 7) (7, 0) 685)) (.leaf (0, 7) (1, 6) 968)) (.leaf (0, 7) (6, 2) 685)) (.leaf (0, 7) (5, 1) 880)) (.leaf (0, 7) (8, 0) 968)) (.fork (8, 0) (.fork (5, 1) (.fork (6, 2) (.fork (1, 6) part23 (.fork (1, 8) (.leaf (0, 8) (1, 6) 267) (.leaf (0, 8) (1, 6) 147))) (.leaf (0, 7) (6, 2) 377)) (.leaf (0, 8) (5, 1) 343)) (.leaf (0, 7) (8, 0) 533)))

def part25 : Tree :=
  (.fork (0, 7) (.fork (8, 1) (.fork (3, 2) part14 part17) (.fork (3, 2) (.fork (2, 6) (.fork (0, 8) part21 (.leaf (8, 1) (0, 8) 685)) (.leaf (8, 1) (2, 6) 1369)) (.leaf (8, 1) (3, 2) 1760))) (.fork (8, 1) (.fork (3, 2) (.fork (2, 6) part24 (.fork (2, 7) (.leaf (0, 7) (2, 6) 968) (.leaf (0, 7) (2, 6) 533))) (.leaf (0, 7) (3, 2) 1245)) (.leaf (0, 7) (8, 1) 1369)))

def part26 : Tree :=
  (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (7, 2) (4, 0) 242)) (.fork (4, 0) (.leaf (7, 0) (4, 2) 242) (.leaf (7, 0) (4, 2) 484))) (.leaf (7, 2) (2, 7) 189)) (.leaf (7, 2) (5, 0) 484)) (.leaf (7, 2) (1, 8) 377))

def part27 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (7, 2) (4, 0) 440)) (.fork (4, 0) .star (.leaf (7, 2) (4, 0) 440))) (.leaf (7, 2) (2, 7) 343)) (.leaf (7, 2) (5, 0) 880)) (.leaf (7, 2) (1, 8) 685)) part26)

def part28 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (7, 2) (4, 0) 242)) (.fork (4, 0) .star (.leaf (7, 2) (4, 0) 242))) (.leaf (7, 2) (2, 7) 189)) (.leaf (7, 2) (5, 0) 484)) (.leaf (6, 2) (1, 8) 267)) (.leaf (6, 2) (7, 0) 753))

def part29 : Tree :=
  (.fork (0, 8) (.fork (8, 0) (.fork (5, 1) (.fork (6, 2) (.fork (1, 6) part27 (.leaf (7, 2) (1, 6) 968)) (.fork (1, 6) part28 (.leaf (6, 2) (1, 6) 267))) (.leaf (7, 2) (5, 1) 1760)) (.fork (7, 0) (.leaf (7, 2) (8, 0) 1936) (.leaf (7, 2) (8, 0) 1065))) (.leaf (7, 2) (0, 8) 1369))

def part30 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (3, 2) (4, 0) 220)) (.fork (4, 0) .star (.leaf (3, 2) (4, 0) 220))) (.leaf (3, 2) (2, 7) 242)) (.leaf (3, 2) (5, 0) 440)) (.leaf (3, 2) (1, 8) 343)) (.leaf (3, 2) (7, 0) 685))

def part31 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (3, 2) (4, 0) 121)) (.fork (4, 0) .star (.leaf (3, 2) (4, 0) 121))) (.leaf (3, 2) (2, 7) 134)) (.leaf (3, 2) (5, 0) 242)) (.leaf (3, 2) (1, 8) 189)) (.leaf (3, 2) (7, 0) 377))

def part32 : Tree :=
  (.fork (2, 6) (.fork (0, 8) (.fork (8, 0) (.fork (5, 1) (.fork (6, 2) (.fork (1, 6) part30 (.leaf (3, 2) (1, 6) 343)) (.fork (1, 6) part31 (.leaf (3, 2) (1, 6) 189))) (.leaf (3, 2) (5, 1) 623)) (.leaf (3, 2) (8, 0) 1369)) (.leaf (3, 2) (0, 8) 685)) (.leaf (3, 2) (2, 6) 685))

def part33 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (6, 1) (4, 0) 440)) (.leaf (6, 1) (4, 2) 623)) (.leaf (6, 1) (2, 7) 343)) (.leaf (6, 1) (5, 0) 623)) (.leaf (6, 1) (1, 8) 242)) (.leaf (6, 1) (7, 0) 968))

def part34 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (6, 1) (4, 0) 242)) (.leaf (6, 1) (4, 2) 343)) (.leaf (6, 1) (2, 7) 189)) (.leaf (6, 1) (5, 0) 343)) (.leaf (6, 1) (1, 8) 134)) (.leaf (6, 1) (7, 0) 533))

def part35 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (5, 1) (4, 0) 220)) (.leaf (5, 1) (4, 2) 312)) (.leaf (5, 1) (2, 7) 242)) (.leaf (6, 1) (5, 0) 623)) (.leaf (6, 1) (1, 8) 242)) (.fork (5, 0) (.leaf (5, 1) (7, 0) 343) (.leaf (5, 1) (7, 0) 343)))

def part36 : Tree :=
  (.fork (8, 0) (.fork (5, 1) (.fork (6, 2) (.fork (1, 6) part33 (.leaf (6, 1) (1, 6) 343)) (.fork (1, 6) part34 (.leaf (6, 1) (1, 6) 189))) (.fork (6, 2) (.fork (1, 6) part35 (.leaf (6, 1) (1, 6) 343)) (.leaf (5, 1) (6, 2) 484))) (.leaf (6, 1) (8, 0) 2738))

def part37 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (6, 1) (4, 0) 242)) (.leaf (6, 1) (4, 2) 343)) (.leaf (6, 1) (2, 7) 189)) (.leaf (6, 1) (5, 0) 343)) (.leaf (6, 1) (1, 8) 134)) (.leaf (6, 1) (7, 0) 533))

def part38 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (5, 1) (4, 0) 121)) (.leaf (5, 1) (4, 2) 172)) (.leaf (5, 1) (2, 7) 134)) (.leaf (6, 1) (5, 0) 343)) (.leaf (6, 1) (1, 8) 134)) (.fork (5, 0) (.leaf (5, 1) (7, 0) 189) (.leaf (5, 1) (7, 0) 189)))

def part39 : Tree :=
  (.fork (0, 8) (.fork (8, 0) (.fork (5, 1) (.fork (6, 2) (.fork (1, 6) part37 (.leaf (6, 1) (1, 6) 189)) (.leaf (8, 1) (6, 2) 377)) (.fork (6, 2) (.fork (1, 6) part38 (.leaf (6, 1) (1, 6) 189)) (.leaf (5, 1) (6, 2) 267))) (.leaf (6, 1) (8, 0) 1506)) (.leaf (8, 1) (0, 8) 377))

def part40 : Tree :=
  (.fork (8, 1) (.fork (3, 2) (.fork (2, 6) (.fork (0, 8) part36 (.leaf (6, 1) (0, 8) 968)) (.leaf (6, 1) (2, 6) 968)) (.fork (6, 2) (.leaf (6, 1) (3, 2) 880) (.leaf (6, 1) (3, 2) 484))) (.fork (3, 2) (.fork (2, 6) part39 (.leaf (6, 1) (2, 6) 533)) (.fork (6, 2) (.leaf (6, 1) (3, 2) 484) (.leaf (6, 1) (3, 2) 267))))

def part41 : Tree :=
  (.fork (6, 1) (.fork (7, 2) part25 (.fork (0, 7) (.fork (8, 1) (.fork (3, 2) (.fork (2, 6) part29 (.leaf (7, 2) (2, 6) 1369)) part32) (.leaf (7, 2) (8, 1) 3872)) (.leaf (7, 2) (0, 7) 1936))) (.fork (7, 2) (.fork (0, 7) part40 (.leaf (6, 1) (0, 7) 2738)) (.fork (6, 2) (.leaf (6, 1) (7, 2) 2738) (.leaf (6, 1) (7, 2) 1506))))

def part42 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (3, 1) (4, 0) 400)) (.leaf (3, 1) (4, 2) 566)) (.leaf (3, 1) (2, 7) 440)) (.leaf (3, 1) (5, 0) 566)) (.leaf (3, 1) (1, 8) 312)) (.leaf (3, 1) (7, 0) 880))

def part43 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (3, 1) (4, 0) 400)) (.leaf (3, 1) (4, 2) 566)) (.leaf (3, 1) (2, 7) 440)) (.leaf (3, 1) (5, 0) 566)) (.leaf (3, 1) (1, 8) 312)) (.leaf (3, 1) (7, 0) 880))

def part44 : Tree :=
  (.fork (0, 8) (.fork (8, 0) (.fork (5, 1) (.fork (6, 2) (.fork (1, 6) part42 (.leaf (3, 1) (1, 6) 440)) (.leaf (3, 1) (6, 2) 623)) (.fork (6, 2) (.fork (1, 6) part43 (.leaf (3, 1) (1, 6) 440)) (.leaf (3, 1) (6, 2) 623))) (.leaf (3, 1) (8, 0) 1760)) (.leaf (3, 1) (0, 8) 623))

def part45 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (3, 1) (4, 0) 400)) (.leaf (3, 1) (4, 2) 566)) (.leaf (3, 1) (2, 7) 440)) (.leaf (3, 1) (5, 0) 566)) (.leaf (3, 1) (1, 8) 312)) (.leaf (3, 1) (7, 0) 880))

def part46 : Tree :=
  (.fork (2, 6) (.fork (0, 8) (.fork (8, 0) (.fork (5, 1) (.fork (6, 2) (.fork (1, 6) part45 (.leaf (3, 1) (1, 6) 440)) (.leaf (3, 1) (6, 2) 623)) (.leaf (3, 2) (5, 1) 1132)) (.leaf (3, 1) (8, 0) 1760)) (.leaf (3, 1) (0, 8) 623)) (.leaf (3, 1) (2, 6) 880))

def part47 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (3, 1) (4, 0) 220)) (.leaf (3, 1) (4, 2) 312)) (.leaf (3, 1) (2, 7) 242)) (.leaf (3, 1) (5, 0) 312)) (.leaf (3, 1) (1, 8) 172)) (.leaf (3, 1) (7, 0) 484))

def part48 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (3, 1) (4, 0) 220)) (.leaf (3, 1) (4, 2) 312)) (.leaf (3, 1) (2, 7) 242)) (.leaf (3, 1) (5, 0) 312)) (.leaf (3, 1) (1, 8) 172)) (.leaf (3, 1) (7, 0) 484))

def part49 : Tree :=
  (.fork (0, 8) (.fork (8, 0) (.fork (5, 1) (.fork (6, 2) (.fork (1, 6) part47 (.leaf (3, 1) (1, 6) 242)) (.leaf (3, 1) (6, 2) 343)) (.fork (6, 2) (.fork (1, 6) part48 (.leaf (3, 1) (1, 6) 242)) (.leaf (3, 1) (6, 2) 343))) (.leaf (3, 1) (8, 0) 968)) (.leaf (3, 1) (0, 8) 343))

def part50 : Tree :=
  (.fork (7, 2) (.fork (0, 7) (.fork (8, 1) (.fork (3, 2) (.fork (2, 6) part44 (.leaf (3, 1) (2, 6) 880)) part46) (.fork (3, 2) (.fork (2, 6) part49 (.leaf (3, 1) (2, 6) 484)) (.leaf (8, 1) (3, 2) 1760))) (.leaf (3, 1) (0, 7) 2490)) (.fork (3, 2) (.leaf (3, 1) (7, 2) 2490) (.leaf (3, 1) (7, 2) 2490)))

def part51 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (3, 1) (4, 0) 220)) (.leaf (3, 1) (4, 2) 312)) (.leaf (3, 1) (2, 7) 242)) (.leaf (3, 1) (5, 0) 312)) (.leaf (3, 1) (1, 8) 172)) (.leaf (3, 1) (7, 0) 484))

def part52 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (3, 1) (4, 0) 220)) (.leaf (3, 1) (4, 2) 312)) (.leaf (3, 1) (2, 7) 242)) (.leaf (3, 1) (5, 0) 312)) (.leaf (3, 1) (1, 8) 172)) (.leaf (3, 1) (7, 0) 484))

def part53 : Tree :=
  (.fork (0, 8) (.fork (8, 0) (.fork (5, 1) (.fork (6, 2) (.fork (1, 6) part51 (.leaf (3, 1) (1, 6) 242)) (.leaf (3, 1) (6, 2) 343)) (.fork (6, 2) (.fork (1, 6) part52 (.leaf (3, 1) (1, 6) 242)) (.leaf (3, 1) (6, 2) 343))) (.leaf (3, 1) (8, 0) 968)) (.leaf (3, 1) (0, 8) 343))

def part54 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (3, 1) (4, 0) 121)) (.leaf (3, 1) (4, 2) 172)) (.leaf (3, 1) (2, 7) 134)) (.leaf (3, 1) (5, 0) 172)) (.leaf (3, 1) (1, 8) 95)) (.leaf (3, 1) (7, 0) 267))

def part55 : Tree :=
  (.fork (7, 0) (.fork (1, 8) (.fork (5, 0) (.fork (2, 7) (.fork (4, 2) (.fork (4, 0) .star (.leaf (3, 1) (4, 0) 121)) (.leaf (3, 1) (4, 2) 172)) (.leaf (3, 1) (2, 7) 134)) (.leaf (3, 1) (5, 0) 172)) (.leaf (3, 1) (1, 8) 95)) (.leaf (3, 1) (7, 0) 267))

def part56 : Tree :=
  (.fork (0, 8) (.fork (8, 0) (.fork (5, 1) (.fork (6, 2) (.fork (1, 6) part54 (.leaf (3, 1) (1, 6) 134)) (.leaf (3, 1) (6, 2) 189)) (.fork (6, 2) (.fork (1, 6) part55 (.leaf (3, 1) (1, 6) 134)) (.leaf (3, 1) (6, 2) 189))) (.leaf (3, 1) (8, 0) 533)) (.leaf (3, 1) (0, 8) 189))

def part57 : Tree :=
  (.fork (0, 7) (.fork (8, 1) (.fork (3, 2) (.fork (2, 6) part53 (.leaf (3, 1) (2, 6) 484)) (.fork (6, 2) (.leaf (6, 1) (3, 2) 880) (.leaf (6, 1) (3, 2) 968))) (.fork (3, 2) (.fork (2, 6) part56 (.leaf (3, 1) (2, 6) 267)) (.leaf (8, 1) (3, 2) 968))) (.leaf (3, 1) (0, 7) 1369))

def tree : Tree :=
  (.fork (3, 1) part41 (.fork (6, 1) part50 (.fork (7, 2) part57 (.fork (3, 2) (.leaf (3, 1) (7, 2) 1369) (.leaf (3, 1) (7, 2) 1369)))))

theorem checked : tree.check 1 (new (k:=1) ((1:Fin 3),(0:Fin 2))) (occupied (new (k:=1) ((1:Fin 3),(0:Fin 2)))) ∅ ∅=true := by decide +kernel

theorem total : tree.price=201644 := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Grouped.DS10
