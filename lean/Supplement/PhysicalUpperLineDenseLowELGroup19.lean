module

public import Supplement.PhysicalUpperLineDenseLowELMask

/-! Exhaustive depth-zero cylinders for the physical EL dense mask. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest.EL
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

def g76 : Tree :=
  .star

theorem check76 : (g76.check half mask {(7,17)} a76)=true := by decide +kernel

def g77 : Tree :=
  .star

theorem check77 : (g77.check half mask {(9,17)} a77)=true := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Forest.EL
