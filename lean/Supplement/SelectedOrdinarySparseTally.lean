module

public import Supplement.SelectedUpperRowOrdinaryLayerWeights

/-! Exact twelve-site restricted Gram sums. Enumerating only subsets of the common neighbourhood
keeps the arm checks small. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Sparse
open Finset Sarkozy.JointRows Sarkozy.JointRows.StarOps

def directed (tr d : Bool) (i j : I) : ℤ := if tr then matrix d j i else matrix d i j
def neighbors (tr d : Bool) (i : I) : Finset I := univ.filter fun j=>directed tr d i j ≠ 0
def commonSets (tr d : Bool) (i j : I) : Finset (Finset I) :=
  ((neighbors tr d i ∩ neighbors tr d j).powerset).filter fun T=>2≤T.card
def armDot (tr d : Bool) (i j : I) : ℤ := ∑T∈commonSets tr d i j,16*arm T^2
def edgeDot (d : Bool) (i j : I) : ℤ := ∑k,16*matrix d k i*(16*matrix d k j)
def armCap (d : Bool) : ℤ := if d then 15488 else 3232
def edgeCap (d : Bool) : ℤ := if d then 7168 else 2048

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem edge_tally : ∀d i,(∑j,if overlap i j then |edgeDot d i j| else 0)≤edgeCap d := by decide +kernel

theorem arm_tally : ∀tr d i,(∑j,if overlap i j then armDot tr d i j else 0)≤armCap d := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Sparse
