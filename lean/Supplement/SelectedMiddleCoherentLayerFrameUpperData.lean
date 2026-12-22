module

public import Supplement.SelectedMiddleCoherentLayerRawMatrix
public import Sarkozy.PositiveRoots.CoherentTraceKeys

/-! Integer Schur row prices for the physical layer leading matrix; the
key list is checked as a permutation of the physical dictionary projection. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Frame
open Finset Sarkozy.PartV.CoherentDictionary Sarkozy.PositiveRoots Sarkozy.PositiveRoots.CoherentFrame

def layerKeys : List (ℕ × ℕ × ℤ) :=
  [(11, 25, -1), (11, 27, -1), (13, 41, -1), (13, 45, -1), (19, 26, -1), (19, 27, -1),
   (22, 50, -1), (22, 54, 1), (25, 11, -1), (25, 27, 1), (26, 19, -1), (26, 27, 1),
   (27, 11, -1), (27, 19, -1), (27, 25, 1), (27, 26, 1), (27, 27, 1), (37, 44, -1),
   (37, 45, 1), (38, 52, -1), (38, 54, 1), (41, 13, -1), (41, 45, 1), (44, 37, -1),
   (44, 45, -1), (45, 13, -1), (45, 37, 1), (45, 41, 1), (45, 44, -1), (45, 45, 1),
   (50, 22, -1), (50, 54, -1), (52, 38, -1), (52, 54, -1), (54, 22, 1), (54, 38, 1),
   (54, 50, -1), (54, 52, -1), (54, 54, 1)]

theorem keys_perm : (dictionary39.map (fun sc=>(CoherentMean.layerCode sc.1 0,CoherentMean.layerCode sc.1 1,
    if 0<sc.2 then (1:ℤ) else -1))).Perm layerKeys := by decide +kernel

theorem numerator_keys (i j : Fin 64) :
    CoherentMean.layerNumerator i j=keyCell (keyRow layerKeys i.val) i.val j.val := by
  rw [←keyCell_keyRow,←keyCell_perm keys_perm]
  unfold keyCell CoherentMean.layerNumerator
  rw [List.map_map];rfl

def upperPrice (i j : Fin 64) : ℕ :=
  5*((CoherentEndpoint.starReal .layer i j).natAbs+(CoherentEndpoint.starImag .layer i j).natAbs)+
    (keyCell (keyRow layerKeys i.val) i.val j.val).natAbs

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1000000 in
theorem upper_rows : ∀ i : Fin 64,(∑ j,upperPrice i j)≤15 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1000000 in
theorem upper_symm : ∀ i j : Fin 64,upperPrice i j=upperPrice j i := by decide +kernel

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Frame
