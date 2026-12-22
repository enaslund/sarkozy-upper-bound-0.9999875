module

public import Supplement.SelectedUpperRowOrderedCounts

/-! Six explicit insertion schedules for the two physical graph laws of the
three outstanding geometries. Lean computes each charge from the original
two-layer edge relation, starting with precisely the middle row labelled. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrderedCounts
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings

def physicalCount (f g : FType) {Λ : Type} (A : Finset (f.Obj × g.Obj × Λ)) (v : f.Obj × g.Obj × Λ) : ℕ :=
  (A.filter fun u => twoLayerEdge f.rel g.rel u v = true ∨ twoLayerEdge f.rel g.rel v u = true).card

theorem physicalCount_eq (f g : FType) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (A : Finset (f.Obj × g.Obj × Λ)) (v : f.Obj × g.Obj × Λ) :
    nbrCount (fieldGraph f g Λ) A v = physicalCount f g A v := by
  unfold nbrCount physicalCount
  congr 1
  exact Finset.filter_congr fun u _ => by rw [fieldGraph,mem_twoLayerGraph,mem_twoLayerGraph]

set_option maxRecDepth 12000 in
def ordinaryFoldE : Order (@physicalCount .E .F (Fin 2)) (rowSet (Equiv.refl (Fin 3 × Fin 3 × Fin 2)) 1) 5640 where
  vertices := [(0,0,0), (0,1,0), (0,1,1), (0,2,0), (2,0,0), (0,2,1),
    (2,0,1), (2,1,0), (2,1,1), (2,2,0), (0,0,1), (2,2,1)]
  nodup := by decide +kernel
  cover := by decide +kernel
  fresh := by decide +kernel
  degree := by decide +kernel
  budget := by decide +kernel

set_option maxRecDepth 12000 in
def ordinaryFoldF : Order (@physicalCount .F .F (Fin 2)) (rowSet (Equiv.refl (Fin 3 × Fin 3 × Fin 2)) 1) 8454 where
  vertices := [(0,0,0), (0,2,0), (2,0,0), (2,2,0), (0,0,1), (2,1,0),
    (0,2,1), (2,1,1), (2,2,1), (0,1,0), (0,1,1), (2,0,1)]
  nodup := by decide +kernel
  cover := by decide +kernel
  fresh := by decide +kernel
  degree := by decide +kernel
  budget := by decide +kernel

set_option maxRecDepth 12000 in
def reservedLayerE : Order (@physicalCount .E .L (Fin 1)) (rowSet (Equiv.refl (Fin 3 × ZMod 6 × Fin 1)) 1) 7248 where
  vertices := [(0,0,0), (0,1,0), (2,2,0), (0,4,0), (2,0,0), (0,2,0),
    (2,3,0), (0,5,0), (2,1,0), (0,3,0), (2,4,0), (2,5,0)]
  nodup := by decide +kernel
  cover := by decide +kernel
  fresh := by decide +kernel
  degree := by decide +kernel
  budget := by decide +kernel

set_option maxRecDepth 12000 in
def reservedLayerF : Order (@physicalCount .F .L (Fin 1)) (rowSet (Equiv.refl (Fin 3 × ZMod 6 × Fin 1)) 1) 18906 where
  vertices := [(0,0,0), (2,1,0), (0,2,0), (0,3,0), (2,2,0), (0,1,0),
    (2,0,0), (2,4,0), (0,5,0), (2,3,0), (0,4,0), (2,5,0)]
  nodup := by decide +kernel
  cover := by decide +kernel
  fresh := by decide +kernel
  degree := by decide +kernel
  budget := by decide +kernel

set_option maxRecDepth 12000 in
def ordinaryLayerE : Order (@physicalCount .E .L (Fin 2)) (rowSet (Equiv.refl (Fin 3 × ZMod 6 × Fin 2)) 1) 733272 where
  vertices := [(0,3,1), (2,5,0), (2,0,0), (0,3,0), (0,2,0), (2,5,1),
    (2,1,1), (0,1,0), (0,2,1), (2,4,0), (2,4,1), (2,0,1),
    (0,4,1), (0,0,1), (0,1,1), (2,3,1), (2,2,1), (0,0,0),
    (0,5,1), (2,3,0), (0,5,0), (0,4,0), (2,1,0), (2,2,0)]
  nodup := by decide +kernel
  cover := by decide +kernel
  fresh := by decide +kernel
  degree := by decide +kernel
  budget := by decide +kernel

set_option maxRecDepth 12000 in
def ordinaryLayerF : Order (@physicalCount .F .L (Fin 2)) (rowSet (Equiv.refl (Fin 3 × ZMod 6 × Fin 2)) 1) 2513328 where
  vertices := [(0,4,1), (2,0,0), (2,5,0), (0,4,0), (0,1,0), (2,0,1),
    (2,3,1), (0,5,0), (0,1,1), (2,5,1), (2,3,0), (0,0,1),
    (0,5,1), (0,2,0), (2,2,1), (2,4,0), (2,4,1), (2,2,0),
    (0,3,0), (0,2,1), (0,3,1), (2,1,0), (2,1,1), (0,0,0)]
  nodup := by decide +kernel
  cover := by decide +kernel
  fresh := by decide +kernel
  degree := by decide +kernel
  budget := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrderedCounts
