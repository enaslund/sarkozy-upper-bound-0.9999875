module

public import Supplement.SelectedUpperRowReservedFoldTransfer

/-! The single-layer FF law on three charted triples. The physical pair at
fixed middle triple has four middle incidences and five forward cross edges. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold
open Finset Sarkozy.FiveType Sarkozy.FiveType.TwoCoord Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockRows
open Sarkozy.Labellings Sarkozy.UpperRecords Sarkozy.TailCorr
variable {p : ℕ} [Fact p.Prime]
abbrev GF := fieldGraph .F .F (Fin 1)
noncomputable abbrev F (n : TailNonempty p) := rowLaw1 (tailFieldLaws p n) .F rfl .F

def FoldAdmissible (b x y : Y p) : Prop :=
  Function.Injective (fun v : Fin 3×Fin 3=>![x,b,y] v.1 v.2) ∧
  quadraticChar (ZMod p) (b 2-x 0)=1 ∧ quadraticChar (ZMod p) (x 2-b 0)=1 ∧
  quadraticChar (ZMod p) (b 2-y 0)=1 ∧ quadraticChar (ZMod p) (y 2-b 0)=1 ∧
  quadraticChar (ZMod p) (y 1-x 0)=1 ∧ quadraticChar (ZMod p) (y 2-x 0)=1 ∧
  quadraticChar (ZMod p) (y 0-x 1)=1 ∧ quadraticChar (ZMod p) (y 2-x 1)=1 ∧
  quadraticChar (ZMod p) (y 1-x 2)=1

private def nineEdges : List ((Fin 3×Fin 3)×(Fin 3×Fin 3)) :=
  [((0,0),(1,2)),((1,0),(0,2)),((2,0),(1,2)),((1,0),(2,2)),((0,0),(2,1)),((0,0),(2,2)),
   ((0,1),(2,0)),((0,1),(2,2)),((0,2),(2,1))]

private theorem ff_edges (u v : Fin 3×Fin 3×Fin 1) :
    (u,v)∈GF.E ↔ ((u.1,u.2.1),(v.1,v.2.1))∈nineEdges :=
  (mem_twoLayerGraph ..).trans ((by decide +kernel : ∀ u v : Fin 3×Fin 3×Fin 1,
    twoLayerEdge typeF typeF u v=true ↔ ((u.1,u.2.1),(v.1,v.2.1))∈nineEdges) u v)

theorem fold_graph_mem (x b y : X p) :
    (rowReadEquiv (cOne .F)).symm ![x,b,y]∈injLabellings (ZMod p) GF ↔
      FoldAdmissible (chart p b) (chart p x) (chart p y) := by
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
  change z∈injLabellings (ZMod p) (GF : OrientedGraph (Fin 3×Fin 3×Fin 1)) ↔ _
  rw [mem_injLabellings_iff_feasible (GF : OrientedGraph (Fin 3×Fin 3×Fin 1)) z]
  have edges : (∀ e∈GF.E,e.1∈(univ : Finset (Fin 3×Fin 3×Fin 1)) → e.2∈(univ : Finset (Fin 3×Fin 3×Fin 1)) →
      quadraticChar (ZMod p) (z e.2-z e.1)=1) ↔
      ∀ e∈nineEdges,quadraticChar (ZMod p) (A e.2-A e.1)=1 := by
    constructor
    · rintro h ⟨⟨a,i⟩,d,j⟩ he
      simpa only [comp] using h ((a,i,0),(d,j,0)) ((ff_edges _ _).mpr he) (mem_univ _) (mem_univ _)
    · rintro h ⟨u,v⟩ he _ _
      rw [comp,comp]
      exact h _ ((ff_edges _ _).mp he)
  change (_ ∧ _) ↔ _
  rw [edges]
  simp only [mem_univ,true_implies] 
  change (Function.Injective z ∧ _) ↔ _
  rw [inj]
  simp [nineEdges,FoldAdmissible,A]

open Classical in
theorem fold_weight (n : TailNonempty p) (x b y : X p) :
    (F n).weight ![x,b,y]=if FoldAdmissible (chart p b) (chart p x) (chart p y) then
      1/((injLabellings (ZMod p) GF).card:ℝ) else 0 := by
  change ((lam1 (tailFieldLaws p n) .F .F).map (fun z=>(rows0 z : Fin 3→X p))).weight ![x,b,y]=_
  rw [one0F_eq,graph_row_weight]
  change (if _∈injLabellings (ZMod p) GF then _ else _)=_
  split
  next h => exact (ite_eq_left ((fold_graph_mem x b y).mp h)).symm
  next h => exact (ite_eq_right (fun e=>h ((fold_graph_mem x b y).mpr e))).symm

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold
