module

public import Supplement.PhysicalUpperLineDenseLowELMask

/-! Exhaustive depth-zero cylinders for the physical EL dense mask. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest.EL
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

def g68 : Tree :=
  .fork (0,16) (.fork (2,16) (.fork (6,16) (.fork (8,16) (.fork (1,17) (.fork (3,17) (.fork (9,17) (.fork (7,17) .star (.fork (11,15) .star (.leaf (7,17) (11,15) 87893 95573 1))) (.fork (7,17) (.leaf (7,15) (9,17) 89429 95573 2) (.leaf (7,15) (9,17) 89429 95573 2))) (.fork (7,17) (.leaf (7,15) (3,17) 89943 95573 4) (.leaf (7,15) (3,17) 89943 95573 4))) (.fork (7,17) (.leaf (7,15) (1,17) 98141 95573 8) (.leaf (7,15) (1,17) 98141 95573 8))) (.leaf (7,15) (8,16) 28230 161304 2)) (.leaf (7,15) (6,16) 16131 161304 3)) (.leaf (7,15) (2,16) 27475 161304 6)) (.leaf (7,15) (0,16) 15190 161304 8)

theorem check68 : (g68.check half mask {(7,15)} a68)=true := by decide +kernel

def g69 : Tree :=
  .fork (0,16) (.fork (2,16) (.fork (6,16) (.fork (8,16) (.fork (1,17) (.fork (3,17) (.fork (7,17) (.fork (9,17) .star (.leaf (11,15) (9,17) 87509 95573 1)) (.leaf (11,15) (7,17) 87893 95573 2)) (.leaf (11,15) (3,17) 88053 95573 4)) (.leaf (11,15) (1,17) 88061 95573 8)) (.leaf (11,15) (8,16) 149220 161304 1)) (.leaf (11,15) (6,16) 137121 161304 2)) (.leaf (11,15) (2,16) 148465 161304 3)) (.leaf (11,15) (0,16) 136180 161304 4)

theorem check69 : (g69.check half mask {(11,15)} a69)=true := by decide +kernel

def g70 : Tree :=
  .fork (1,17) (.fork (3,17) (.fork (7,17) (.fork (9,17) .star (.leaf (0,16) (9,17) 39388 64560 4)) (.leaf (0,16) (7,17) 15190 64560 6)) (.leaf (0,16) (3,17) 37878 64560 12)) (.leaf (0,16) (1,17) 13308 64560 16)

theorem check70 : (g70.check half mask {(0,16)} a70)=true := by decide +kernel

def g71 : Tree :=
  .fork (1,17) (.fork (3,17) (.fork (7,17) (.fork (9,17) .star (.leaf (2,16) (9,17) 51673 64560 3)) (.leaf (2,16) (7,17) 27475 64560 4)) (.leaf (2,16) (3,17) 50163 64560 8)) (.leaf (2,16) (1,17) 25593 64560 12)

theorem check71 : (g71.check half mask {(2,16)} a71)=true := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest.EL
