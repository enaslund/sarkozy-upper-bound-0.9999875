module

public import Supplement.SelectedUpperRowEdgeBias

/-! A frozen graph vertex has exactly its signed-neighbour cell. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.EdgeBias
open Finset Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime] {V : Type} [Fintype V] [DecidableEq V]

def neighbors (G : OrientedGraph V) (R : Finset V) (w : V) :=
  R.filter fun t=>(t,w)∈G.E ∨ (w,t)∈G.E

def cellOf (G : OrientedGraph V) (R : Finset V) (x : V→ZMod p) (w : V) : Cell (R.image x) where
  roots := (neighbors G R w).image x
  contained := image_mono x (filter_subset ..)
  sgn := fun z=>if ∃t∈R, (t,w)∈G.E ∧ x t=z then 1 else -1
  pm := by intro z _;split <;> simp
  bounded := by intro z;split <;> norm_num

omit [Fact p.Prime] [Fintype V] in
theorem degree_exact (G : OrientedGraph V) (R : Finset V) (x : V→ZMod p) (w : V)
    (h : Set.InjOn x (R : Set V)) : (cellOf G R x w).roots.card = nbrCount G R w := by
  change ((neighbors G R w).image x).card=(neighbors G R w).card
  exact card_image_of_injOn (fun a ha b hb=>h (mem_filter.mp ha).1 (mem_filter.mp hb).1)

theorem values_vertex (h3 : p%4=3) (G : OrientedGraph V) (R : Finset V) (x : V→ZMod p)
    (inj : Set.InjOn x (R: Set V)) (w : V) :
    (cellOf G R x w).values = vertexAdmissible G R x w := by
  let A := cellOf G R x w
  have left (t : V) (ht : t∈R) (e : (t,w)∈G.E) : A.sgn (x t)=1 :=
    ite_eq_left ⟨t,ht,e,rfl⟩
  have right (t : V) (ht : t∈R) (e : (w,t)∈G.E) : A.sgn (x t)= -1 := by
    apply ite_eq_right
    rintro ⟨a,ha,v,k⟩
    obtain rfl := inj ha ht k
    exact G.oriented _ _ e v
  have root (t : V) (ht : t∈R) (h : (t,w)∈G.E ∨ (w,t)∈G.E) : x t∈A.roots :=
    mem_image_of_mem x (mem_filter.mpr ⟨ht,h⟩)
  ext y
  simp only [Cell.values,vertexAdmissible,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨ny,h⟩
    refine ⟨ny,fun t ht e=>(h (x t) (root t ht (Or.inl e))).trans (left t ht e),?_⟩
    intro t ht e
    have a := (h (x t) (root t ht (Or.inr e))).trans (right t ht e)
    have B := ReservedFold.chi_rev h3 y (x t)
    omega
  · rintro ⟨ny,ins,outs⟩
    refine ⟨ny,?_⟩
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (show z∈(neighbors G R w).image x from hz)
    obtain ⟨m,e|e⟩ := mem_filter.mp ht
    · exact (ins t m e).trans (left t m e).symm
    · have a := outs t m e
      have B := ReservedFold.chi_rev h3 y (x t)
      change _=A.sgn (x t)
      rw [right t m e];omega

end Sarkozy.RecordInduction.UpperPrime.JointRows.EdgeBias
