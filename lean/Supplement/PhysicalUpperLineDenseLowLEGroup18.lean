module

public import Supplement.PhysicalUpperLineDenseLowLEMask

/-! Exhaustive depth-zero cylinders for the physical LE dense mask. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest.LE
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

def g72 : Tree :=
  .star

theorem check72 : (g72.check half mask {(9,17)} a72)=true := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest.LE
