module

public import Supplement.SelectedUpperRowEdgeCells

/-! In the ordinary layer geometry the two graphs share a common subgraph.
The matching row adds forty arcs and the fold row adds sixty-four arcs. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerEdgeWalk
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws
abbrev V := Fin 3 × ZMod 6 × Fin 2
abbrev Arc := V×V

def fullE (fold : Bool) : Finset Arc :=
  univ.filter fun e=> if fold then twoLayerEdge typeF typeL e.1 e.2 = true
    else twoLayerEdge typeE typeL e.1 e.2 = true

def side (t : Fin 3) (n : Fin 12) : V := (t,(n.val/2:ℕ),⟨n.val%2,by omega⟩)
def f (i j : Fin 12) : Arc := (side 0 i,side 2 j)
def e (i j : Fin 12) : Arc := (side 2 j,side 0 i)

/-- Eight common rotation arcs remain in the reference graph along with every middle pin. -/
def retained : List Arc := [f 0 4, f 0 5, f 1 4, f 1 5, f 2 10, f 2 11, f 3 10,
    f 3 11]

def order : Bool → List Arc
  | false => [e 6 11, e 7 11, e 8 4, e 7 10, e 1 8, e 0 8, e 1 9,
    e 8 5, e 3 7, e 0 9, f 7 3, e 2 7, f 7 2, f 5 8,
    e 9 4, e 6 10, f 6 3, f 4 8, e 3 6, f 4 9, e 11 3,
    e 4 0, e 4 1, e 10 3, f 11 7, f 5 9, e 5 0, f 6 2,
    f 8 0, e 11 2, e 5 1, f 8 1, f 11 6, e 10 2, f 9 0,
    e 2 6, e 9 5, f 10 7, f 9 1, f 10 6]
  | true => [f 2 4, f 3 4, f 2 1, f 0 10, f 0 11, f 1 11, f 1 10,
    f 1 3, f 2 5, f 8 10, f 9 10, f 7 4, f 1 2, f 2 0,
    f 0 3, f 9 11, f 0 2, f 3 5, f 8 11, f 6 4, f 6 5,
    f 3 1, f 3 0, f 7 5, f 7 3, f 7 2, f 6 2, f 6 3,
    f 9 1, f 8 1, f 7 8, f 5 2, f 8 0, f 5 3, f 8 7,
    f 7 9, f 6 8, f 10 1, f 5 8, f 10 8, f 11 8, f 6 9,
    f 11 1, f 9 0, f 11 0, f 5 9, f 5 7, f 4 8, f 5 6,
    f 10 0, f 10 9, f 11 9, f 8 6, f 4 2, f 4 9, f 11 6,
    f 11 7, f 10 7, f 10 6, f 9 7, f 9 6, f 4 3, f 4 7,
    f 4 6]

def quotes : Bool → List ℕ
  | false => [16140, 34491, 16140, 32875, 16140, 32875, 34491, 32875, 16140,
    70002, 16140, 32875, 34491, 16140, 34491, 70002, 32875, 34491,
    34491, 32875, 16140, 16140, 34491, 34491, 32875, 70002, 32875,
    70002, 74548, 74548, 70002, 158140, 70002, 70002, 70002, 158140,
    158140, 158140, 374402, 374402]
  | true => [74548, 158140, 34491, 74548, 158140, 158140, 374402, 74981, 339104,
    74981, 164059, 74981, 164059, 164059, 151210, 151210, 328189, 374402,
    328189, 164059, 151210, 151210, 328189, 328189, 74548, 158140, 158140,
    374402, 74548, 158140, 74981, 74981, 158140, 151210, 74981, 164059,
    151210, 74981, 74548, 70002, 74981, 328189, 328189, 374402, 339104,
    158140, 151210, 164059, 164059, 729373, 374402, 798271, 328189, 328189,
    729373, 339104, 729373, 798271, 1704850, 1904197, 4045977, 1704850, 4045977,
    9585895]

def quote (b : Bool) (k : ℕ) := (quotes b)[k]?.getD 0

def pinned (t w : V) := (t.1==1 || w.1==1) && twoLayerEdge typeE typeL t w
def core : Finset Arc := (univ.filter fun z=>pinned z.1 z.2=true) ∪ retained.toFinset
def arcs (b : Bool) (k : ℕ) := core ∪ ((order b).take k).toFinset

theorem contained (b : Bool) (k : ℕ) : arcs b k ⊆ fullE b := by
  have ol : ∀b : Bool,∀z∈order b,z∈fullE b := by decide +kernel
  intro z h
  rcases mem_union.mp h with c|l
  · have good : ∀b : Bool,core⊆fullE b := by decide +kernel
    exact good b c
  · exact ol b z (List.mem_of_mem_take (List.mem_toFinset.mp l))

def full (b : Bool) : OrientedGraph V := if b then fieldGraph .F .L (Fin 2) else fieldGraph .E .L (Fin 2)

theorem original (b : Bool) (z : Arc) : z∈fullE b ↔ z∈(full b).E := by
  cases b <;> simp [full,fullE,fieldGraph,mem_twoLayerGraph] <;> rfl

def graph (b : Bool) (k : ℕ) : OrientedGraph V where
  E := arcs b k
  loopless := fun v h=>(full b).loopless v ((original b _).mp (contained b k h))
  oriented := fun u v h q=>(full b).oriented u v ((original b _).mp (contained b k h))
    ((original b _).mp (contained b k q))

def length (b : Bool) := (order b).length

def assigned (b : Bool) (k : ℕ) : Arc := (order b)[k]?.getD (f 0 0)

def frozenSet (u v : V) := univ \ {u,v}
def prior (b : Bool) (k : ℕ) (t w : V) :=
    (pinned t w || retained.contains (t,w)) || ((order b).take k).contains (t,w)

theorem prior_iff (b : Bool) (k : ℕ) (t w : V) : prior b k t w=true ↔ (t,w)∈arcs b k := by
  simp [prior,arcs,core,or_assoc]

def degree (b : Bool) (k : ℕ) (u v w : V) :=
  ((frozenSet u v).filter fun t=>prior b k t w=true ∨ prior b k w t=true).card

def mid : Finset V := univ.filter fun t=>t.1=1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checked : ∀b : Bool, ∀k : Fin (length b),
    let u := (assigned b k).1
    let v := (assigned b k).2
    prior b k u v=false ∧ degree b k u v u≤9 ∧ degree b k u v v≤9 ∧
      100*EdgeBias.best 34 (degree b k u v u) (degree b k u v v) ≤98*quote b k ∧
      quote b k≤20000000 ∧ (frozenSet u v).card≤34 ∧ mid⊆frozenSet u v := by
  intro b;cases b <;> dsimp only <;> decide +kernel

theorem next (b : Bool) (k : ℕ) (hk : k<length b) :
    arcs b (k+1)=insert (assigned b k) (arcs b k) := by
  unfold arcs assigned
  rw [List.take_succ_eq_append_getElem hk,List.getElem?_eq_getElem hk]
  ext z;simp [or_comm]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ends (b : Bool) : arcs b (length b)=fullE b := by cases b <;> decide +kernel

theorem initial : graph true 0=graph false 0 := by rfl

theorem physical (b : Bool) : graph b (length b) = if b then
    (fieldGraph .F .L (Fin 2) : OrientedGraph V) else fieldGraph .E .L (Fin 2) := by
  have E (P Q : OrientedGraph V) (h : P.E=Q.E) : P=Q := by cases P;cases Q;simp_all
  cases b <;> apply E <;> rw [show (graph _ _).E=arcs _ _ from rfl,ends] <;>
    apply Finset.ext <;> intro z <;> simp [fullE,fieldGraph,mem_twoLayerGraph] <;> rfl

theorem middle : mid=rowSet (Equiv.refl V) 1 := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerEdgeWalk
