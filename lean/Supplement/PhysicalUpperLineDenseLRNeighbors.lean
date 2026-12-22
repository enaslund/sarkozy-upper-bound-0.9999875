module
public import Supplement.PhysicalUpperLineDenseLowLRNonstar
public import Supplement.PhysicalUpperLineDenseSynthesis

/-! A weighted Schur certificate on the full singleton/star dictionary
for each physical LR component separately. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix
open Sarkozy.Extraction Sarkozy.ExtractionK
abbrev Key := Feat I (dictionary 0)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def base : Finset (I×I) := Forest.mask false
def rowAdj : I→Finset I := ![
  {2,8,10,14,16},{9,11,15,17},{6,10,12,16},
  {7,11,13,17},{6,8,12,14},{7,9,13,15},
  {2,4,14,16},{3,5,15,17},{0,4,12,16},
  {1,5,13,17},{0,2,12,14},{1,3,13,15},
  {2,4,8,10},{3,5,9,11},{0,4,6,10},
  {1,5,7,11},{0,2,6,8},{1,3,7,9}]

def colAdj : I→Finset I := ![
  {8,10,14,16},{9,11,15,17},{0,6,10,12,16},
  {7,11,13,17},{6,8,12,14},{7,9,13,15},
  {2,4,14,16},{3,5,15,17},{0,4,12,16},
  {1,5,13,17},{0,2,12,14},{1,3,13,15},
  {2,4,8,10},{3,5,9,11},{0,4,6,10},
  {1,5,7,11},{0,2,6,8},{1,3,7,9}]

theorem rowAdj_ok : ∀ i,rowAdj i=intH base i := by decide +kernel
theorem colAdj_ok : ∀ i,colAdj i=coverRowH base i := by decide +kernel


end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
