module

public import Supplement.PhysicalUpperLineDenseLowLEMask

/-! Exhaustive depth-zero cylinders for the physical LE dense mask. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest.LE
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

def g56 : Tree :=
  .fork (0,16) (.fork (6,16) (.fork (2,16) (.fork (8,16) (.fork (7,5) (.fork (13,5) (.fork (9,5) (.fork (15,5) (.fork (1,11) (.fork (13,11) (.fork (3,11) (.fork (15,11) (.fork (1,17) (.fork (7,17) (.fork (3,17) (.fork (9,17) .star (.leaf (14,10) (9,17) 104844 108912 1)) (.leaf (14,10) (3,17) 103206 108912 2)) (.leaf (14,10) (7,17) 80654 108912 3)) (.leaf (14,10) (1,17) 78764 108912 4)) (.leaf (14,10) (15,11) 209676 197616 1)) (.leaf (14,10) (3,11) 103206 197616 2)) (.leaf (14,10) (13,11) 233870 197616 3)) (.leaf (14,10) (1,11) 111020 197616 6)) (.leaf (14,10) (15,5) 209676 199002 2)) (.leaf (14,10) (9,5) 104844 199002 2)) (.leaf (14,10) (13,5) 234374 199002 4)) (.leaf (14,10) (7,5) 113414 199002 6)) (.leaf (14,10) (8,16) 174766 174778 1)) (.leaf (14,10) (2,16) 175018 174778 2)) (.leaf (14,10) (6,16) 179118 174778 4)) (.leaf (14,10) (0,16) 179182 174778 8)

theorem check56 : (g56.check half mask {(14,10)} a56)=true := by decide +kernel

def g57 : Tree :=
  .fork (7,5) (.fork (13,5) (.fork (9,5) (.fork (15,5) (.fork (1,11) (.fork (13,11) (.fork (3,11) (.fork (15,11) (.fork (1,17) (.fork (7,17) (.fork (3,17) (.fork (9,17) .star (.leaf (0,16) (9,17) 39388 64560 4)) (.leaf (0,16) (3,17) 37750 64560 6)) (.leaf (0,16) (7,17) 15198 64560 12)) (.leaf (0,16) (1,17) 13308 64560 16)) (.leaf (0,16) (15,11) 144220 153264 4)) (.leaf (0,16) (3,11) 37750 153264 8)) (.leaf (0,16) (13,11) 168414 153264 12)) (.leaf (0,16) (1,11) 45564 153264 23)) (.leaf (0,16) (15,5) 144220 154650 6)) (.leaf (0,16) (9,5) 39388 154650 8)) (.leaf (0,16) (13,5) 168918 154650 16)) (.leaf (0,16) (7,5) 47958 154650 23)

theorem check57 : (g57.check half mask {(0,16)} a57)=true := by decide +kernel

def g58 : Tree :=
  .fork (7,5) (.fork (13,5) (.fork (9,5) (.fork (15,5) (.fork (1,11) (.fork (13,11) (.fork (3,11) (.fork (15,11) (.fork (1,17) (.fork (7,17) (.fork (3,17) (.fork (9,17) .star (.leaf (6,16) (9,17) 40333 64560 3)) (.leaf (6,16) (3,17) 38695 64560 4)) (.leaf (6,16) (7,17) 16143 64560 8)) (.leaf (6,16) (1,17) 14253 64560 12)) (.leaf (6,16) (15,11) 145165 153264 3)) (.leaf (6,16) (3,11) 38695 153264 6)) (.leaf (6,16) (13,11) 169359 153264 8)) (.leaf (6,16) (1,11) 46509 153264 16)) (.leaf (6,16) (15,5) 145165 154650 4)) (.leaf (6,16) (9,5) 40333 154650 6)) (.leaf (6,16) (13,5) 169863 154650 12)) (.leaf (6,16) (7,5) 48903 154650 16)

theorem check58 : (g58.check half mask {(6,16)} a58)=true := by decide +kernel

def g59 : Tree :=
  .fork (7,5) (.fork (13,5) (.fork (9,5) (.fork (15,5) (.fork (1,11) (.fork (13,11) (.fork (3,11) (.fork (15,11) (.fork (1,17) (.fork (7,17) (.fork (3,17) (.fork (9,17) .star (.leaf (2,16) (9,17) 51609 64560 2)) (.leaf (2,16) (3,17) 49971 64560 2)) (.leaf (2,16) (7,17) 27419 64560 4)) (.leaf (2,16) (1,17) 25529 64560 6)) (.leaf (2,16) (15,11) 156441 153264 2)) (.leaf (2,16) (3,11) 49971 153264 3)) (.leaf (2,16) (13,11) 180635 153264 4)) (.leaf (2,16) (1,11) 57785 153264 8)) (.leaf (2,16) (15,5) 156441 154650 2)) (.leaf (2,16) (9,5) 51609 154650 3)) (.leaf (2,16) (13,5) 181139 154650 6)) (.leaf (2,16) (7,5) 60179 154650 8)

theorem check59 : (g59.check half mask {(2,16)} a59)=true := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest.LE
