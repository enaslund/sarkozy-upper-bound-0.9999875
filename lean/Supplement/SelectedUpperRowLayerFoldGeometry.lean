module

public import Supplement.SelectedUpperRowLayerFoldReference

/-! Exact injective-labelling support of the eighteen-edge reserved layer-field
fold. The exposed middle constraints consist of two directed pins per site. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.PartV
  Sarkozy.PartVLaws Sarkozy.BlockRows Sarkozy.Labellings Sarkozy.UpperRecords Sarkozy.Peyre
open LayerCycles (chart orbit X Y)
abbrev G := fieldGraph .F .L (Fin 1)
variable {p : ℕ} [Fact p.Prime]
noncomputable abbrev F (n : TailNonempty p) := rowLaw1 (tailFieldLaws p n) .F rfl .L

def pinned (u v : Fin 3×I) : Prop :=
  u.1≠v.1 ∧ (u.1=1 ∨ v.1=1) ∧ u.2.1=v.2.1 ∧ v.2.2=u.2.2+1

def between (u v : Fin 3×I) : Prop := u.1=0 ∧ v.1=2 ∧ coeff u.2 v.2=1

def Admissible (b x y : Y p) : Prop :=
  let w := fun u : Fin 3×I=> (![x,b,y] u.1) u.2.1 u.2.2
  Function.Injective w ∧ ∀u v,pinned u v ∨ between u v → quadraticChar (ZMod p) (w v-w u)=1

private def sites : (Fin 3×I) ≃ (Fin 3×ZMod 6×Fin 1) where
  toFun v := (v.1,orbit v.2,0)
  invFun v := (v.1,orbit.symm v.2.1)
  left_inv v := by simp
  right_inv v := by rcases v with ⟨a,j,l⟩;change (a,orbit (orbit.symm j),0)=(a,j,l);rw [orbit.apply_symm_apply,Fin.fin_one_eq_zero l]

private theorem edges (u v : Fin 3×I) : (sites u,sites v)∈G.E ↔ pinned u v ∨ between u v := by
  apply (mem_twoLayerGraph ..).trans
  apply (show ∀ u v : Fin 3×I,twoLayerEdge typeF typeL (sites u) (sites v)=true ↔
    pinned u v ∨ between u v from ?_) u v
  unfold pinned between
  decide +kernel

theorem graph_mem (x b y : X p) :
    (rowReadEquiv (cOne .L)).symm ![x,b,y]∈injLabellings (ZMod p) G ↔
      Admissible (chart p b) (chart p x) (chart p y) := by
  let z : Fin 3×ZMod 6×Fin 1→ZMod p := (rowReadEquiv (cOne .L)).symm ![x,b,y]
  let w := fun u : Fin 3×I=> (![chart p x,chart p b,chart p y] u.1) u.2.1 u.2.2
  have comp (v : Fin 3×I) : z (sites v)=w v := by rcases v with ⟨a,t,j⟩;fin_cases a <;> rfl
  change z∈injLabellings (ZMod p) (G : OrientedGraph (Fin 3×ZMod 6×Fin 1)) ↔ _
  rw [mem_injLabellings_iff_feasible (G : OrientedGraph (Fin 3×ZMod 6×Fin 1)) z]
  constructor
  · intro H
    refine ⟨fun i j eq=>sites.injective (H.1 _ (mem_univ _) _ (mem_univ _) ((comp i).trans (eq.trans (comp j).symm))),?_⟩
    intro u v h
    exact (by simpa only [comp] using H.2 (sites u,sites v) ((edges u v).mpr h) (mem_univ _) (mem_univ _) :
      quadraticChar (ZMod p) (w v-w u)=1)
  · rintro ⟨hi,H⟩
    constructor
    · intro i _ j _ eq
      obtain ⟨u,rfl⟩ := sites.surjective i
      obtain ⟨v,rfl⟩ := sites.surjective j
      exact congrArg sites (hi ((comp u).symm.trans (eq.trans (comp v))))
    · rintro ⟨i,v⟩ h _ _
      obtain ⟨u,rfl⟩ := sites.surjective i
      obtain ⟨v,rfl⟩ := sites.surjective v
      simpa only [comp] using (H u v ((edges u v).mp h) : quadraticChar (ZMod p) (w v-w u)=1)

open Classical in
theorem row_weight (n : TailNonempty p) (x b y : X p) :
    (F n).weight ![x,b,y]=if Admissible (chart p b) (chart p x) (chart p y) then
      1/((injLabellings (ZMod p) G).card:ℝ) else 0 := by
  change ((lam1 (tailFieldLaws p n) .F .L).map (fun z=>(rows0 z : Fin 3→X p))).weight ![x,b,y]=_
  rw [one0F_eq,graph_row_weight]
  split
  next h => exact ite_eq_left ((graph_mem x b y).mpr h)
  next h => exact ite_eq_right (fun e=>h ((graph_mem x b y).mp e))

open LayerCycles (Site M prev next edge)

theorem support_iff (b x y : Y p) :
    Admissible b x y ↔
      Function.Injective (fun u : Fin 3×I=> (![x,b,y] u.1) u.2.1 u.2.2) ∧
      (∀ t, LayerCycles.Row b t (x t) ∧ LayerCycles.Row b t (y t)) ∧
      ∀ i j : I,coeff i j=1 → edge (x i.1 i.2) (y j.1 j.2) := by
  let w := fun u : Fin 3×I=> (![x,b,y] u.1) u.2.1 u.2.2
  have pn : ∀ j,prev (next j)=j ∧ next (prev j)=j := by decide
  constructor
  · rintro ⟨inj,links⟩
    have row (a : Fin 3) (h : a≠1) (t : Fin 2) : LayerCycles.Row b t (fun j=>w (a,t,j)) := by
      intro j
      refine ⟨?_,?_,?_⟩
      · rintro e
        obtain ⟨⟨t',k⟩,_,e⟩ := mem_image.mp e
        exact h (congrArg Prod.fst (@inj (a,t,j) (1,t',k) e.symm))
      · exact links (1,t,prev j) (a,t,j) (Or.inl ⟨h.symm,Or.inl rfl,rfl,(pn j).2.symm⟩)
      · exact links (a,t,j) (1,t,next j) (Or.inl ⟨h,Or.inr rfl,rfl,rfl⟩)
    exact ⟨inj,fun t=>⟨row 0 (by decide) t,row 2 (by decide) t⟩,
      fun i j h=>links (0,i) (2,j) (Or.inr ⟨rfl,rfl,h⟩)⟩
  · rintro ⟨inj,rows,links⟩
    refine ⟨inj,?_⟩
    rintro ⟨a,t,k⟩ ⟨d,t',j⟩ (h|h)
    · obtain ⟨ne,mid,rfl,rfl⟩ := h
      have e (z : LayerCycles.T p) (hz : LayerCycles.Row b t z) : edge (b t k) (z (next k)) := by
        simpa only [(pn k).1] using (hz (next k)).2.1
      have left := (rows t).1
      have right := (rows t).2
      fin_cases a <;> fin_cases d <;> first | exact (ne rfl).elim | exact (left k).2.2 | exact (right k).2.2 | exact e _ left | exact e _ right | exact False.elim ((by decide : ¬((0:Fin 3)=1 ∨ (2:Fin 3)=1)) mid) | exact False.elim ((by decide : ¬((2:Fin 3)=1 ∨ (0:Fin 3)=1)) mid)
    · obtain ⟨rfl,rfl,c⟩ := h
      exact links (t,k) (t',j) c

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold
