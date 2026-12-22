module

public import Supplement.PhysicalUpperLineDenseLowLEMask

/-! Exhaustive depth-zero cylinders for the physical LE dense mask. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest.LE
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

def g68 : Tree :=
  .fork (1,17) (.fork (7,17) (.fork (3,17) (.fork (9,17) .star (.leaf (15,11) (9,17) 87389 87413 1)) (.leaf (15,11) (3,17) 87893 87413 2)) (.leaf (15,11) (7,17) 96093 87413 4)) (.leaf (15,11) (1,17) 96221 87413 8)

theorem check68 : (g68.check half mask {(15,11)} a68)=true := by decide +kernel

def g69 : Tree :=
  .star

theorem check69 : (g69.check half mask {(1,17)} a69)=true := by decide +kernel

def g70 : Tree :=
  .star

theorem check70 : (g70.check half mask {(7,17)} a70)=true := by decide +kernel

def g71 : Tree :=
  .star

theorem check71 : (g71.check half mask {(3,17)} a71)=true := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest.LE
