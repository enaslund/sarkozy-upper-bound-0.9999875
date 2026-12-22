module

public import Supplement.PhysicalUpperLineDenseMixedKernel

/-! Exact insertion orders and graded Weil prices on the original eighteen-site
half, two copies with one half fixed, and three copies with two halves fixed.
All contributing labels and all coefficient matrices are checked in Lean. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Insertion.External
open Finset
open Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion (ValidOrder)

def oldOrder : List I := [2,10,12,4,6,14,0,8,16,3,11,13,5,7,15,1,9,17]

def singleOrder (v : Fin 3) (a : Fin 4) (flip : Bool) : List I :=
  if isRL v then [0,4,14,6,2,10,12,8,16,1,5,15,7,3,11,13,9,17]
  else if a=0 then (if flip then [3,11,13,5,7,15,1,9,17,4,6,14,2,8,12,10,16,0] else [3,11,13,5,7,15,1,9,17,4,8,12,0,6,14,10,16,2])
  else if flip then [0,10,14,4,8,12,2,6,16,3,11,13,5,7,15,1,9,17] else oldOrder

def mixedOrder (v : Fin 3) (a : Fin 4) : List I :=
  if isRL v then [0,2,4,6,14,10,12,8,16,1,3,5,7,15,11,13,9,17]
  else singleOrder v a true

def halfCost : ℕ × ℕ := (28,1033)
def oldCost : ℕ × ℕ := (3060,45006)
def singleCost : ℕ × ℕ := (3556,51118)
def mixedCost : ℕ × ℕ := (131108,1511406)

set_option maxRecDepth 100000 in
theorem half_order : ∀ s, ValidOrder (original s) ∅ oldOrder halfCost := by decide +kernel

set_option maxRecDepth 100000 in
theorem old_order : ∀ s, ValidOrder (matrix s (original s)) (pinned 18) (oldOrder.map (right 18)) oldCost := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem single_order : ∀ v a b, ValidOrder (matrix (isRL v) (oriented b (component v a)))
    (pinned 18) ((singleOrder v a b).map (right 18)) singleCost := by decide +kernel

set_option maxRecDepth 100000 in
theorem mixed_order : ∀ v a, ValidOrder (matrix (isRL v) (twice (component v a)))
    (pinned 36) ((mixedOrder v a).map (right 36)) mixedCost := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Insertion.External
