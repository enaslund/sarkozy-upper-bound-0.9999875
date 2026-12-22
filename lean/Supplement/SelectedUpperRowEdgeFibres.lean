module

public import Supplement.SelectedUpperRowEdgePairs
public import Supplement.SelectedUpperRowEdgeCells

/-! Freeze every vertex except the two endpoints of the changing arc.
Both graph counts use exactly the same frozen labels and injectivity. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.EdgeBias
open Finset Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime] {V : Type} [Fintype V] [DecidableEq V]

def frozen (u v : V) := univ \ {u,v}
theorem frozen_mem {u v t : V} : t∈frozen u v ↔ t≠u ∧ t≠v := by simp [frozen,not_or]

private theorem after (G : OrientedGraph V) (R : Finset V) (x : V→ZMod p) (u v : V)
    (nu : u∉R) (b : Bool) (uv : (u,v)∈G.E ↔ b=true) (vu : (v,u)∉G.E) (c : ZMod p) :
    vertexAdmissible G (insert u R) (Function.update x u c) v =
      (vertexAdmissible G R x v).filter (option b c) := by
  classical
  have old (t : V) (ht : t∈R) : Function.update x u c t=x t :=
    Function.update_of_ne (fun q : t=u=>nu (q ▸ ht)) _ _
  ext z
  simp only [vertexAdmissible,mem_filter,mem_univ,true_and,mem_image,not_exists,not_and]
  constructor
  · rintro ⟨inj,ins,outs⟩
    have n : z≠c := fun q=>inj u (mem_insert_self ..) (by rw [Function.update_self,q])
    have hd : option b c z := by
      cases b with
      | false => exact n
      | true => change quadraticChar (ZMod p) (z-c)=1;simpa only [Function.update_self] using ins u (mem_insert_self ..) (uv.mpr rfl)
    exact ⟨⟨fun t h q=>inj t (mem_insert_of_mem h) ((old _ h).trans q),
      fun t h q=>by simpa only [old t h] using ins t (mem_insert_of_mem h) q,
      fun t h q=>by simpa only [old t h] using outs t (mem_insert_of_mem h) q⟩,hd⟩
  · rintro ⟨⟨inj,ins,outs⟩,hd⟩
    have ne : c≠z := by
      cases b with
      | false => exact Ne.symm hd
      | true =>
        change quadraticChar (ZMod p) (z-c)=1 at hd
        rintro rfl
        simp at hd
    refine ⟨?_,?_,?_⟩ <;> intro t h <;> rcases mem_insert.mp h with rfl|h
    · simpa only [Function.update_self] using ne
    · simpa only [old t h] using inj t h
    · intro e
      cases b with
      | false => exact (by simpa using uv.mp e : False).elim
      | true => change quadraticChar (ZMod p) (z-c)=1 at hd;simpa only [Function.update_self] using hd
    · simpa only [old t h] using ins t h
    · exact fun e=>(vu e).elim
    · simpa only [old t h] using outs t h

theorem terminal (G : OrientedGraph V) (x : V→ZMod p) (u v : V) (diff : u≠v) (b : Bool)
    (uv : (u,v)∈G.E ↔ b=true) (vu : (v,u)∉G.E) (hx : Feasible (ZMod p) G (frozen u v) x) :
    extCount G (frozen u v) x=choices (vertexAdmissible G (frozen u v) x u)
      (vertexAdmissible G (frozen u v) x v) b := by
  classical
  let R := frozen u v
  have hu : u∉R := fun h=>(frozen_mem.mp h).1 rfl
  have hv : v∉insert u R := fun h=>(mem_insert.mp h).elim diff.symm (fun t=>(frozen_mem.mp t).2 rfl)
  have all : insert v (insert u R)=univ := by ext t;by_cases i : t=u <;> by_cases j : t=v <;> simp [R,frozen,i,j]
  rw [extCount_insert G x hu,choices]
  apply sum_congr rfl;intro c hc
  let y := Function.update x u c
  have hi := feasible_insert hx hu hc
  rw [extCount_insert G y hv]
  have eq := after G R x u v hu b uv vu c
  change vertexAdmissible G (insert u R) y v=_ at eq
  calc
    _ = ∑z∈vertexAdmissible G (insert u R) y v,1 := by
      apply sum_congr rfl;intro z hz
      have h := feasible_insert hi hv hz
      rw [all] at h ⊢
      exact extCount_univ G h
    _ = _ := by rw [eq];simp [R]

end Sarkozy.RecordInduction.UpperPrime.JointRows.EdgeBias
