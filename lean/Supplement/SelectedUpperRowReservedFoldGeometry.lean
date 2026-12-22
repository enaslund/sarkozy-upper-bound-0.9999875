module

public import Supplement.SelectedUpperRowReservedEdgeLaw

/-! The reserved EF matching graph has three sites on each of its three
rows. At a fixed middle triple, its physical conditional pair is uniform
on nine distinct labels satisfying six directed Paley edges. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold
open Finset Sarkozy.FiveType Sarkozy.FiveType.TwoCoord Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockRows
open Sarkozy.Labellings Sarkozy.UpperRecords
abbrev Q := FieldTy.F.Obj × Unit
abbrev X (p : ℕ) := Q→ZMod p
abbrev Y (p : ℕ) := Fin 3→ZMod p
def chart (p : ℕ) : X p ≃ Y p where
  toFun x i := x (i,())
  invFun x j := x j.1
  left_inv _ := rfl
  right_inv _ := rfl
abbrev G := fieldGraph .E .F (Fin 1)
variable {p : ℕ} [Fact p.Prime]
noncomputable abbrev E (n : TailNonempty p) := rowLaw1 (tailFieldLaws p n) .E rfl .F

def Admissible (b x y : Y p) : Prop :=
  Function.Injective (fun v : Fin 3×Fin 3=>![x,b,y] v.1 v.2) ∧
  quadraticChar (ZMod p) (b 2-x 0)=1 ∧ quadraticChar (ZMod p) (x 2-b 0)=1 ∧
  quadraticChar (ZMod p) (b 2-y 0)=1 ∧ quadraticChar (ZMod p) (y 2-b 0)=1 ∧
  quadraticChar (ZMod p) (y 2-x 0)=1 ∧ quadraticChar (ZMod p) (x 2-y 0)=1

private theorem graph_edges (u v : Fin 3 × Fin 3 × Fin 1) :
    (u,v)∈G.E ↔ u.1≠v.1 ∧ u.2.1=0 ∧ v.2.1=2 :=
  (mem_twoLayerGraph ..).trans ((by decide +kernel : ∀ u v : Fin 3 × Fin 3 × Fin 1,
    twoLayerEdge typeE typeF u v=true ↔ u.1≠v.1 ∧ u.2.1=0 ∧ v.2.1=2) u v)

theorem graph_mem (x b y : X p) :
    (rowReadEquiv (cOne .F)).symm ![x,b,y]∈injLabellings (ZMod p) G ↔
      Admissible (chart p b) (chart p x) (chart p y) := by
  let z : Fin 3×Fin 3×Fin 1→ZMod p := (rowReadEquiv (cOne .F)).symm ![x,b,y]
  let A := fun v : Fin 3×Fin 3=>![chart p x,chart p b,chart p y] v.1 v.2
  have comp (v : Fin 3×Fin 3×Fin 1) : z v=A (v.1,v.2.1) := by
    obtain ⟨a,i,j⟩ := v
    fin_cases a <;> rfl
  have inj : Function.Injective z ↔ Function.Injective A := by
    constructor
    · intro h u v e
      exact congrArg (fun q : Fin 3×Fin 3×Fin 1=>(q.1,q.2.1))
        (@h (u.1,u.2,0) (v.1,v.2,0) ((comp (u.1,u.2,0)).trans (e.trans (comp (v.1,v.2,0)).symm)))
    · intro h u v e
      have eq := h ((comp u).symm.trans (e.trans (comp v)))
      exact Prod.ext (congrArg (fun w : Fin 3×Fin 3=>w.1) eq) (Prod.ext (congrArg (fun w : Fin 3×Fin 3=>w.2) eq) (Subsingleton.elim ..))
  change z∈injLabellings (ZMod p) (G : OrientedGraph (Fin 3 × Fin 3 × Fin 1)) ↔ _
  rw [mem_injLabellings_iff_feasible (G : OrientedGraph (Fin 3 × Fin 3 × Fin 1)) z]
  constructor
  · intro h
    have edge (a d : Fin 3) (ne : a≠d) : quadraticChar (ZMod p) (A (d,2)-A (a,0))=1 := by
      simpa only [comp] using h.2 ((a,0,0),(d,2,0)) ((graph_edges _ _).mpr ⟨ne,rfl,rfl⟩) (mem_univ _) (mem_univ _)
    exact ⟨inj.mp (fun _ _ eq=>h.1 _ (mem_univ _) _ (mem_univ _) eq),
      edge 0 1 (by decide),edge 1 0 (by decide),edge 2 1 (by decide),edge 1 2 (by decide),
      edge 0 2 (by decide),edge 2 0 (by decide)⟩
  · rintro ⟨hi,e01,e10,e21,e12,e02,e20⟩
    refine ⟨fun _ _ _ _ eq=>inj.mpr hi eq,?_⟩
    rintro ⟨⟨a,i,l⟩,⟨d,j,m⟩⟩ h _ _
    obtain ⟨ne,rfl,rfl⟩ := (graph_edges _ _).mp h
    simp only [comp]
    fin_cases a <;> fin_cases d <;> first | exact (ne rfl).elim | exact e01 | exact e10 | exact e21 | exact e12 | exact e02 | exact e20

theorem row_eq (n : TailNonempty p) : E n=
    (graphLaw G (n.one .E .F)).map (rowRead (Equiv.refl _) (cOne .F)) := one0E_eq p n .F

open Classical in
theorem row_weight (n : TailNonempty p) (x b y : X p) :
    (E n).weight ![x,b,y]=if Admissible (chart p b) (chart p x) (chart p y) then
      1/((injLabellings (ZMod p) G).card:ℝ) else 0 := by
  rw [row_eq,graph_row_weight G (n.one .E .F) (cOne .F) ![x,b,y]]
  change (if _∈injLabellings (ZMod p) G then _ else _)=_
  split
  next h => exact (ite_eq_left ((graph_mem x b y).mp h)).symm
  next h => exact (ite_eq_right (fun e=>h ((graph_mem x b y).mpr e))).symm

theorem middle_inj (n : TailNonempty p) (b : X p) (hb : (nuOf (E n)).weight b≠0) :
    Function.Injective (chart p b) := by
  have h := graph_middle_injective G (n.one .E .F) (cOne .F) b (by rwa [←row_eq])
  exact fun _ _ e=>congrArg Prod.fst (h e)

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold
