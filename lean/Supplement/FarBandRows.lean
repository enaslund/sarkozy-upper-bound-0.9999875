module

public import Supplement.FarBandLayout
public import Supplement.FarPrice0Part0
public import Supplement.FarPrice1Part0
public import Supplement.FarPrice2Part0
public import Supplement.FarPrice3Part0
public import Supplement.FarPrice4Part0
public import Supplement.FarPrice5Part0
public import Supplement.FarPrice6Part0
public import Supplement.FarPrice7Part0
public import Supplement.FarPrice8Part0
public import Supplement.FarPrice8Part1
public import Supplement.FarPrice8Part2
public import Supplement.FarPrice8Part3
public import Supplement.FarPrice8Part4
public import Supplement.FarPrice8Part5
public import Supplement.FarPrice8Part6
public import Supplement.FarPrice8Part7
public import Supplement.FarPrice8Part8
public import Supplement.FarPrice8Part9
public import Supplement.FarPrice8Part10
public import Supplement.FarPrice8Part11
public import Supplement.FarPrice8Part12
public import Supplement.FarPrice8Part13
public import Supplement.FarPrice8Part14
public import Supplement.FarPrice8Part15
public import Supplement.FarPrice8Part16
public import Supplement.FarPrice8Part17
public import Supplement.FarPrice8Part18

/-! The subtotal lists cover each of the nine bands and fit the published ceilings. -/
@[expose] public section

namespace Sarkozy.RecordInduction.ChargeIntervals.Fixed

namespace FarRows0

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def rows : List FarPiece := FarPrice0Part0.pieces

theorem checked : rows.all (fastPriceOK 52) = true := by
  simp only [rows,
    FarPrice0Part0.checked]

theorem layout : farLayoutOK (farKey 0) rows = true := by decide +kernel

end FarRows0

namespace FarRows1

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def rows : List FarPiece := FarPrice1Part0.pieces

theorem checked : rows.all (fastPriceOK 53) = true := by
  simp only [rows,
    FarPrice1Part0.checked]

theorem layout : farLayoutOK (farKey 1) rows = true := by decide +kernel

end FarRows1

namespace FarRows2

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def rows : List FarPiece := FarPrice2Part0.pieces

theorem checked : rows.all (fastPriceOK 54) = true := by
  simp only [rows,
    FarPrice2Part0.checked]

theorem layout : farLayoutOK (farKey 2) rows = true := by decide +kernel

end FarRows2

namespace FarRows3

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def rows : List FarPiece := FarPrice3Part0.pieces

theorem checked : rows.all (fastPriceOK 55) = true := by
  simp only [rows,
    FarPrice3Part0.checked]

theorem layout : farLayoutOK (farKey 3) rows = true := by decide +kernel

end FarRows3

namespace FarRows4

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def rows : List FarPiece := FarPrice4Part0.pieces

theorem checked : rows.all (fastPriceOK 56) = true := by
  simp only [rows,
    FarPrice4Part0.checked]

theorem layout : farLayoutOK (farKey 4) rows = true := by decide +kernel

end FarRows4

namespace FarRows5

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def rows : List FarPiece := FarPrice5Part0.pieces

theorem checked : rows.all (fastPriceOK 57) = true := by
  simp only [rows,
    FarPrice5Part0.checked]

theorem layout : farLayoutOK (farKey 5) rows = true := by decide +kernel

end FarRows5

namespace FarRows6

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def rows : List FarPiece := FarPrice6Part0.pieces

theorem checked : rows.all (fastPriceOK 58) = true := by
  simp only [rows,
    FarPrice6Part0.checked]

theorem layout : farLayoutOK (farKey 6) rows = true := by decide +kernel

end FarRows6

namespace FarRows7

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def rows : List FarPiece := FarPrice7Part0.pieces

theorem checked : rows.all (fastPriceOK 60) = true := by
  simp only [rows,
    FarPrice7Part0.checked]

theorem layout : farLayoutOK (farKey 7) rows = true := by decide +kernel

end FarRows7

namespace FarRows8

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def rows : List FarPiece := FarPrice8Part0.pieces ++ FarPrice8Part1.pieces ++ FarPrice8Part2.pieces ++ FarPrice8Part3.pieces ++ FarPrice8Part4.pieces ++ FarPrice8Part5.pieces ++ FarPrice8Part6.pieces ++ FarPrice8Part7.pieces ++ FarPrice8Part8.pieces ++ FarPrice8Part9.pieces ++ FarPrice8Part10.pieces ++ FarPrice8Part11.pieces ++ FarPrice8Part12.pieces ++ FarPrice8Part13.pieces ++ FarPrice8Part14.pieces ++ FarPrice8Part15.pieces ++ FarPrice8Part16.pieces ++ FarPrice8Part17.pieces ++ FarPrice8Part18.pieces

theorem checked : rows.all (fastPriceOK 64) = true := by
  simp only [rows, List.all_append, Bool.true_and,
    FarPrice8Part0.checked, FarPrice8Part1.checked, FarPrice8Part2.checked, FarPrice8Part3.checked, FarPrice8Part4.checked, FarPrice8Part5.checked, FarPrice8Part6.checked, FarPrice8Part7.checked, FarPrice8Part8.checked, FarPrice8Part9.checked, FarPrice8Part10.checked, FarPrice8Part11.checked, FarPrice8Part12.checked, FarPrice8Part13.checked, FarPrice8Part14.checked, FarPrice8Part15.checked, FarPrice8Part16.checked, FarPrice8Part17.checked, FarPrice8Part18.checked]

theorem layout : farLayoutOK (farKey 8) rows = true := by decide +kernel

end FarRows8

end Sarkozy.RecordInduction.ChargeIntervals.Fixed
