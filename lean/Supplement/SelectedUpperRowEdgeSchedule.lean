module

public import Supplement.SelectedUpperRowEdgeCells

/-! In the ordinary fold geometry the two graphs share a common subgraph.
The matching row adds four arcs and the fold row adds sixteen arcs. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.EdgeWalk
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws
abbrev V := Fin 3 × Fin 3 × Fin 2
abbrev Arc := V×V

def fullE (fold : Bool) : Finset Arc :=
  univ.filter fun e=> if fold then twoLayerEdge typeF typeF e.1 e.2 = true
    else twoLayerEdge typeE typeF e.1 e.2 = true

def side (t : Fin 3) (n : Fin 6) : V := (t,⟨n.val/2,by omega⟩,⟨n.val%2,by omega⟩)
def f (i j : Fin 6) : Arc := (side 0 i,side 2 j)
def e (i j : Fin 6) : Arc := (side 2 j,side 0 i)

def order : Bool → List Arc
  | false => [e 4 0,e 4 1,e 5 0,e 5 1]
  | true => [f 0 2,f 1 2,f 0 3,f 2 4,f 2 5,f 3 4,f 2 0,f 2 1,
    f 3 5,f 3 0,f 3 1,f 1 3,f 4 2,f 4 3,f 5 2,f 5 3]

def core := fullE true ∩ fullE false
def arcs (b : Bool) (k : ℕ) := core ∪ ((order b).take k).toFinset

def graph (b : Bool) (k : ℕ) : OrientedGraph V where
  E := arcs b k
  loopless := by
    have all : ∀b : Bool,∀v : V,(v,v)∉core ∪ (order b).toFinset := by decide +kernel
    intro v h
    apply all b v
    rcases mem_union.mp h with m|m
    · exact mem_union_left _ m
    · exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp m)))
  oriented := by
    have all : ∀ b : Bool,∀u v : V,(u,v)∈core ∪ (order b).toFinset → (v,u)∉core ∪ (order b).toFinset := by decide +kernel
    have sub : arcs b k⊆core ∪ (order b).toFinset := by
      apply union_subset_union_right
      intro z hz
      exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hz))
    intro u v h q
    exact all b u v (sub h) (sub q)

def length (b : Bool) := (order b).length

def assigned (b : Bool) (k : ℕ) : Arc := (order b)[k]?.getD (f 0 0)

def frozenSet (u v : V) := univ \ {u,v}
def degree (b : Bool) (k : ℕ) (u v w : V) :=
  ((frozenSet u v).filter fun t=>(t,w)∈arcs b k ∨ (w,t)∈arcs b k).card

def mid : Finset V := univ.filter fun t=>t.1=1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checked : ∀b : Bool, ∀k : Fin (length b),
    let u := (assigned b k).1
    let v := (assigned b k).2
    arcs b (k+1)=insert (u,v) (arcs b k) ∧ (u,v)∉arcs b k ∧
    degree b k u v u≤5 ∧ degree b k u v v≤5 ∧ degree b k u v u+degree b k u v v≤6 ∧
    (frozenSet u v).card≤16 ∧ mid⊆frozenSet u v := by
  intro b;cases b <;> dsimp only <;> decide +kernel

theorem ends (b : Bool) : arcs b (length b)=fullE b := by cases b <;> decide +kernel

theorem initial : graph true 0=graph false 0 := by rfl

theorem physical (b : Bool) : graph b (length b) = if b then
    (fieldGraph .F .F (Fin 2) : OrientedGraph V) else fieldGraph .E .F (Fin 2) := by
  have E (P Q : OrientedGraph V) (h : P.E=Q.E) : P=Q := by cases P;cases Q;simp_all
  cases b <;> apply E <;> rw [show (graph _ _).E=arcs _ _ from rfl,ends] <;>
    apply Finset.ext <;> intro z <;> simp [fullE,fieldGraph,mem_twoLayerGraph] <;> rfl

theorem middle : mid=rowSet (Equiv.refl V) 1 := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.EdgeWalk
