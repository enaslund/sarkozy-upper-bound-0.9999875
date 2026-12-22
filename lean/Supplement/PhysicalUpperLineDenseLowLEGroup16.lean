module

public import Supplement.PhysicalUpperLineDenseLowLEMask

/-! Exhaustive depth-zero cylinders for the physical LE dense mask. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest.LE
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

def g64 : Tree :=
  .fork (1,11) (.fork (13,11) (.fork (3,11) (.fork (1,17) (.fork (7,17) (.fork (3,17) (.fork (9,17) (.fork (15,11) .star .star) (.leaf (15,5) (9,17) 87389 89429 2)) (.leaf (15,5) (3,17) 87893 89429 2)) (.leaf (15,5) (7,17) 96093 89429 6)) (.leaf (15,5) (1,17) 96221 89429 12)) (.fork (15,11) (.leaf (15,5) (3,11) 87893 218453 2) (.leaf (15,5) (3,11) 87893 218453 2))) (.fork (15,11) (.leaf (15,5) (13,11) 218461 218453 2) (.leaf (15,5) (13,11) 218461 218453 2))) (.fork (15,11) (.leaf (15,5) (1,11) 95581 218453 4) (.leaf (15,5) (1,11) 95581 218453 4))

theorem check64 : (g64.check half mask {(15,5)} a64)=true := by decide +kernel

def g65 : Tree :=
  .fork (7,17) (.fork (3,17) (.fork (9,17) (.fork (1,17) .star (.fork (13,11) (.fork (3,11) (.fork (15,11) .star (.leaf (1,17) (15,11) 95581 87413 2)) (.leaf (1,17) (3,11) 120181 87413 2)) (.leaf (1,17) (13,11) 120285 87413 4))) (.fork (1,17) (.leaf (1,11) (9,17) 128477 87413 8) (.leaf (1,11) (9,17) 128477 87413 8))) (.fork (1,17) (.fork (3,11) (.leaf (1,11) (3,17) 128885 87413 8) (.leaf (1,11) (3,17) 128885 87413 8)) (.fork (3,11) (.leaf (1,11) (3,17) 128885 87413 8) (.leaf (1,11) (3,17) 128885 87413 16)))) (.fork (1,17) (.leaf (1,11) (7,17) 128861 87413 23) (.leaf (1,11) (7,17) 128861 87413 23))

theorem check65 : (g65.check half mask {(1,11)} a65)=true := by decide +kernel

def g66 : Tree :=
  .fork (1,17) (.fork (7,17) (.fork (3,17) (.fork (9,17) .star (.leaf (13,11) (9,17) 120285 87413 4)) (.fork (3,11) (.leaf (13,11) (3,17) 120663 87413 4) (.leaf (13,11) (3,17) 120663 87413 4))) (.leaf (13,11) (7,17) 120671 87413 16)) (.leaf (13,11) (1,17) 120797 87413 23)

theorem check66 : (g66.check half mask {(13,11)} a66)=true := by decide +kernel

def g67 : Tree :=
  .fork (1,17) (.fork (7,17) (.fork (9,17) (.fork (3,17) .star (.fork (15,11) .star (.leaf (3,17) (15,11) 87893 87413 1))) (.fork (3,17) (.leaf (3,11) (9,17) 120149 87413 2) (.leaf (3,11) (9,17) 120149 87413 2))) (.fork (3,17) (.leaf (3,11) (7,17) 120663 87413 4) (.leaf (3,11) (7,17) 120663 87413 4))) (.fork (3,17) (.leaf (3,11) (1,17) 120821 87413 8) (.leaf (3,11) (1,17) 120821 87413 8))

theorem check67 : (g67.check half mask {(3,11)} a67)=true := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest.LE
