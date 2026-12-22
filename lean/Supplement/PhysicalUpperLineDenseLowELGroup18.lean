module

public import Supplement.PhysicalUpperLineDenseLowELMask

/-! Exhaustive depth-zero cylinders for the physical EL dense mask. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest.EL
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

def g72 : Tree :=
  .fork (1,17) (.fork (3,17) (.fork (7,17) (.fork (9,17) .star (.leaf (6,16) (9,17) 40329 64560 2)) (.leaf (6,16) (7,17) 16131 64560 2)) (.leaf (6,16) (3,17) 38819 64560 4)) (.leaf (6,16) (1,17) 14249 64560 6)

theorem check72 : (g72.check half mask {(6,16)} a72)=true := by decide +kernel

def g73 : Tree :=
  .fork (1,17) (.fork (3,17) (.fork (7,17) (.fork (9,17) .star (.leaf (8,16) (9,17) 52428 64560 1)) (.leaf (8,16) (7,17) 28230 64560 2)) (.leaf (8,16) (3,17) 50918 64560 3)) (.leaf (8,16) (1,17) 26348 64560 4)

theorem check73 : (g73.check half mask {(8,16)} a73)=true := by decide +kernel

def g74 : Tree :=
  .star

theorem check74 : (g74.check half mask {(1,17)} a74)=true := by decide +kernel

def g75 : Tree :=
  .star

theorem check75 : (g75.check half mask {(3,17)} a75)=true := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest.EL
