module

public import Supplement.PhysicalUpperLineDenseLowELMask

/-! Exhaustive depth-zero cylinders for the physical EL dense mask. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest.EL
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

def g64 : Tree :=
  .fork (1,15) (.fork (5,15) (.fork (7,15) (.fork (11,15) (.fork (0,16) (.fork (2,16) (.fork (8,16) (.fork (1,17) (.fork (3,17) (.fork (7,17) (.fork (9,17) (.fork (6,16) .star (.fork (10,14) .star (.leaf (6,16) (10,14) 175018 178858 1))) (.leaf (6,14) (9,17) 40329 112932 2)) (.leaf (6,14) (7,17) 16131 112932 3)) (.leaf (6,14) (3,17) 38819 112932 6)) (.leaf (6,14) (1,17) 14249 112932 8)) (.fork (6,16) (.leaf (6,14) (8,16) 175786 178858 2) (.leaf (6,14) (8,16) 175786 178858 2))) (.fork (6,16) (.leaf (6,14) (2,16) 176043 178858 4) (.leaf (6,14) (2,16) 176043 178858 4))) (.fork (6,16) (.leaf (6,14) (0,16) 180142 178858 8) (.leaf (6,14) (0,16) 180142 178858 8))) (.leaf (6,14) (11,15) 137121 209676 2)) (.leaf (6,14) (7,15) 16131 209676 4)) (.leaf (6,14) (5,15) 138635 209676 6)) (.leaf (6,14) (1,15) 15785 209676 12)

theorem check64 : (g64.check half mask {(6,14)} a64)=true := by decide +kernel

def g65 : Tree :=
  .fork (1,15) (.fork (5,15) (.fork (7,15) (.fork (11,15) (.fork (0,16) (.fork (2,16) (.fork (6,16) (.fork (8,16) (.fork (1,17) (.fork (3,17) (.fork (7,17) (.fork (9,17) .star (.leaf (10,14) (9,17) 100824 112932 1)) (.leaf (10,14) (7,17) 76626 112932 2)) (.leaf (10,14) (3,17) 99314 112932 3)) (.leaf (10,14) (1,17) 74744 112932 4)) (.leaf (10,14) (8,16) 174826 178858 1)) (.leaf (10,14) (6,16) 175018 178858 2)) (.leaf (10,14) (2,16) 175098 178858 4)) (.leaf (10,14) (0,16) 175102 178858 8)) (.leaf (10,14) (11,15) 197616 209676 1)) (.leaf (10,14) (7,15) 76626 209676 2)) (.leaf (10,14) (5,15) 199130 209676 3)) (.leaf (10,14) (1,15) 76280 209676 6)

theorem check65 : (g65.check half mask {(10,14)} a65)=true := by decide +kernel

def g66 : Tree :=
  .fork (0,16) (.fork (2,16) (.fork (6,16) (.fork (8,16) (.fork (3,17) (.fork (7,17) (.fork (9,17) (.fork (1,17) .star (.fork (5,15) (.fork (7,15) (.fork (11,15) .star (.leaf (1,17) (11,15) 87541 95573 2)) (.leaf (1,17) (7,15) 97621 95573 2)) (.leaf (1,17) (5,15) 89565 95573 4))) (.fork (1,17) (.leaf (1,15) (9,17) 89597 95573 8) (.leaf (1,15) (9,17) 89597 95573 8))) (.fork (1,17) (.fork (7,15) (.leaf (1,15) (7,17) 98165 95573 8) (.leaf (1,15) (7,17) 98165 95573 8)) (.fork (7,15) (.leaf (1,15) (7,17) 98165 95573 8) (.leaf (1,15) (7,17) 98165 95573 16)))) (.fork (1,17) (.leaf (1,15) (3,17) 90101 95573 23) (.leaf (1,15) (3,17) 90101 95573 23))) (.leaf (1,15) (8,16) 27884 161304 6)) (.leaf (1,15) (6,16) 15785 161304 8)) (.leaf (1,15) (2,16) 27129 161304 16)) (.leaf (1,15) (0,16) 14844 161304 23)

theorem check66 : (g66.check half mask {(1,15)} a66)=true := by decide +kernel

def g67 : Tree :=
  .fork (0,16) (.fork (2,16) (.fork (6,16) (.fork (8,16) (.fork (1,17) (.fork (3,17) (.fork (7,17) (.fork (9,17) .star (.leaf (5,15) (9,17) 89565 95573 4)) (.fork (7,15) (.leaf (5,15) (7,17) 89943 95573 4) (.leaf (5,15) (7,17) 89943 95573 4))) (.leaf (5,15) (3,17) 90071 95573 16)) (.leaf (5,15) (1,17) 90077 95573 23)) (.leaf (5,15) (8,16) 150734 161304 3)) (.leaf (5,15) (6,16) 138635 161304 4)) (.leaf (5,15) (2,16) 149979 161304 8)) (.leaf (5,15) (0,16) 137694 161304 12)

theorem check67 : (g67.check half mask {(5,15)} a67)=true := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest.EL
