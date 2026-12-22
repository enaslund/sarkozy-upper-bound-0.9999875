module

public import Supplement.SelectedUpperRowTwinPins
public import Supplement.SelectedUpperRowEdgeSchedule

/-! A complete reindexing of the ordinary eighteen-vertex physical graphs.
Signed middle and exterior blocks preserve both layers and all distinctness constraints. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.PartV
  Sarkozy.PartVLaws Sarkozy.BlockRows Sarkozy.Labellings Sarkozy.UpperRecords Sarkozy.ExtractionK Sarkozy.JointRows
open LayerFold (Flat)
open LayerFold.Exterior (Sign)
abbrev X (p : ℕ) := FieldTy.F.Obj×ZMod 2→ZMod p
abbrev V := Fin 3×Fin 6
def pos : Fin 6 ≃ Fin 3×Fin 2 where
  toFun i := (⟨i.val/2,by omega⟩,⟨i.val%2,by omega⟩)
  invFun j := ⟨j.1.val*2+j.2.val,by omega⟩
  left_inv := by decide
  right_inv := by decide
def coords : V≃EdgeWalk.V := (Equiv.refl (Fin 3)).prodCongr pos
def read (p : ℕ) : X p ≃ Flat p := rowReindex (pos.trans (cTwo .F).symm)
def arc (l r : Fin 3) (s : Sign) (u v : V) : Prop :=
  (u.1=l ∧ v.1=r ∧ s u.2 v.2=1) ∨ (v.1=l ∧ u.1=r ∧ s v.2 u.2= -1)
instance (l r : Fin 3) (s : Sign) (u v : V) : Decidable (arc l r s u v) := by unfold arc;infer_instance
def graph (d : Bool) : OrientedGraph EdgeWalk.V := if d then fieldGraph .F .F (Fin 2) else fieldGraph .E .F (Fin 2)
theorem geometry (d : Bool) (u v : V) : (coords u,coords v)∈(graph d).E ↔
    arc 1 0 pinSign u v ∨ arc 1 2 pinSign u v ∨ arc 0 2 (matrix d) u v := by
  have finite : ∀d u v, (if d then twoLayerEdge typeF typeF (coords u) (coords v)
      else twoLayerEdge typeE typeF (coords u) (coords v))=true ↔
      arc 1 0 pinSign u v ∨ arc 1 2 pinSign u v ∨ arc 0 2 (matrix d) u v := by decide +kernel
  cases d with
  | false => simpa only [graph,Bool.false_eq_true,↓reduceIte,fieldGraph,mem_twoLayerGraph,FType.rel] using finite false u v
  | true => simpa only [graph,↓reduceIte,fieldGraph,mem_twoLayerGraph,FType.rel] using finite true u v

variable {p : ℕ} [Fact p.Prime]
def Links (s : Sign) (x y : Flat p) := ∀i j,s i j≠0 →
    quadraticChar (ZMod p) ((s i j:ZMod p)*(y j-x i))=1

private theorem links_of (s : Sign) (hs : ∀i j,s i j=0 ∨ s i j=1 ∨ s i j= -1)
    (w : Fin 3→Flat p) (l r : Fin 3) :
    (∀u v : V,arc l r s u v→quadraticChar (ZMod p) (w v.1 v.2-w u.1 u.2)=1) ↔ Links s (w l) (w r) := by
  have neg (x y : ZMod p) : ((-1:ℤ):ZMod p)*(y-x)=x-y := by push_cast;ring
  constructor
  · intro H i j n
    rcases (hs i j).resolve_left n with z|z
    · simpa only [z,Int.cast_one,one_mul] using H (l,i) (r,j) (Or.inl ⟨rfl,rfl,z⟩)
    · simpa only [z,neg] using H (r,j) (l,i) (Or.inr ⟨rfl,rfl,z⟩)
  · intro H u v a
    obtain ⟨k,i⟩ := u
    obtain ⟨m,j⟩ := v
    rcases a with ⟨rfl,rfl,z⟩|⟨rfl,rfl,z⟩
    · simpa only [z,Int.cast_one,one_mul] using H i j (by rw [z];decide)
    · simpa only [z,neg] using H j i (by rw [z];decide)

def Admissible (d : Bool) (b x y : Flat p) : Prop :=
  Function.Injective (fun u : V=>(![x,b,y] u.1) u.2) ∧ Links pinSign b x ∧ Links pinSign b y ∧ Links (matrix d) x y

theorem graph_mem (d : Bool) (x b y : X p) :
    (rowReadEquiv (cTwo .F)).symm ![x,b,y]∈injLabellings (ZMod p) (graph d) ↔
      Admissible d (read p b) (read p x) (read p y) := by
  let z : EdgeWalk.V→ZMod p := (rowReadEquiv (cTwo .F)).symm ![x,b,y]
  let w : Fin 3→Flat p := ![read p x,read p b,read p y]
  have comp (v : V) : z (coords v)=w v.1 v.2 := by rcases v with ⟨a,j⟩;fin_cases a <;> rfl
  change z∈injLabellings (ZMod p) (graph d) ↔ _
  rw [mem_injLabellings_iff_feasible (graph d) z]
  have iso : (Set.InjOn z (univ : Finset EdgeWalk.V) ∧
      ∀e∈(graph d).E,e.1∈(univ:Finset EdgeWalk.V)→e.2∈(univ:Finset EdgeWalk.V)→
        quadraticChar (ZMod p) (z e.2-z e.1)=1) ↔
      Function.Injective (fun u : V=>w u.1 u.2) ∧
      ∀u v : V,(arc 1 0 pinSign u v ∨ arc 1 2 pinSign u v ∨ arc 0 2 (matrix d) u v)→
        quadraticChar (ZMod p) (w v.1 v.2-w u.1 u.2)=1 := by
    constructor
    · rintro ⟨hi,h⟩
      refine ⟨fun i j eq=>coords.injective (hi (mem_univ _) (mem_univ _) ((comp i).trans (eq.trans (comp j).symm))),?_⟩
      intro u v a
      simpa only [comp] using h (coords u,coords v) ((geometry d u v).mpr a) (mem_univ _) (mem_univ _)
    · rintro ⟨hi,h⟩
      refine ⟨?_,?_⟩
      · intro i _ j _ eq
        obtain ⟨u,rfl⟩ := coords.surjective i
        obtain ⟨v,rfl⟩ := coords.surjective j
        exact congrArg coords (hi ((comp u).symm.trans (eq.trans (comp v))))
      · rintro ⟨i,j⟩ e _ _
        obtain ⟨u,rfl⟩ := coords.surjective i
        obtain ⟨v,rfl⟩ := coords.surjective j
        simpa only [comp] using h u v ((geometry d u v).mp e)
  have q : (∀u v : V,(arc 1 0 pinSign u v ∨ arc 1 2 pinSign u v ∨ arc 0 2 (matrix d) u v)→
        quadraticChar (ZMod p) (w v.1 v.2-w u.1 u.2)=1) ↔
      Links pinSign (w 1) (w 0) ∧ Links pinSign (w 1) (w 2) ∧ Links (matrix d) (w 0) (w 2) := by
    rw [←links_of pinSign (signs false) w 1 0,←links_of pinSign (signs false) w 1 2,←links_of _ (signs d) w 0 2]
    aesop
  exact (show _ ↔ _ from ⟨fun ⟨hi,h⟩=>iso.mp ⟨fun a ha c hc=>hi a ha c hc,h⟩,
    fun h=>let ⟨hi,l⟩:=iso.mpr h; ⟨fun _ ha _ hc=>hi ha hc,l⟩⟩).trans (and_congr_right fun _=>q)

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin
