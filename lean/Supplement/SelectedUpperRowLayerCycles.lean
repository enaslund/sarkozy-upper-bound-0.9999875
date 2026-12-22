module

public import Supplement.SelectedUpperRowReservedFoldVerified

/-! Reserving a layer-field factor leaves two directed three-cycles in the
matching graph. They use the even and odd orbits of the physical rotation. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.PartV
  Sarkozy.PartVLaws Sarkozy.BlockRows Sarkozy.Labellings Sarkozy.UpperRecords Sarkozy.Peyre
abbrev Q := FieldTy.L.Obj × Unit
abbrev X (p : ℕ) := Q→ZMod p
abbrev T (p : ℕ) := Fin 3→ZMod p
abbrev Y (p : ℕ) := Fin 2→T p
abbrev G := fieldGraph .E .L (Fin 1)
variable {p : ℕ} [Fact p.Prime]
noncomputable abbrev E (n : TailNonempty p) := rowLaw1 (tailFieldLaws p n) .E rfl .L

def orbit : Fin 2×Fin 3≃ZMod 6 where
  toFun v := (![![0,2,4],![1,5,3]] : Fin 2→Fin 3→ZMod 6) v.1 v.2
  invFun v := (![(0,0),(1,0),(0,1),(1,2),(0,2),(1,1)] : Fin 6→Fin 2×Fin 3) v
  left_inv := by decide
  right_inv := by decide

def chart (p : ℕ) : X p ≃ Y p where
  toFun x a j := x (orbit (a,j),())
  invFun y q := y (orbit.symm q.1).1 (orbit.symm q.1).2
  left_inv x := by funext ⟨i,u⟩; exact congrArg x (Prod.ext (orbit.apply_symm_apply i) (Subsingleton.elim () u))
  right_inv y := by funext a j; change y (orbit.symm (orbit (a,j))).1 (orbit.symm (orbit (a,j))).2=y a j; rw [orbit.symm_apply_apply]

def Admissible (b x y : Y p) : Prop :=
  let z : Fin 3→Y p := ![x,b,y]
  Function.Injective (fun v : Fin 3×Fin 2×Fin 3=>z v.1 v.2.1 v.2.2) ∧
  ∀ a d : Fin 3,a≠d → ∀ t j,quadraticChar (ZMod p) (z d t (j+1)-z a t j)=1

private def sites : (Fin 3×Fin 2×Fin 3) ≃ (Fin 3×ZMod 6×Fin 1) where
  toFun v := (v.1,orbit v.2,0)
  invFun v := (v.1,orbit.symm v.2.1)
  left_inv v := by simp
  right_inv v := by rcases v with ⟨a,j,l⟩;change (a,orbit (orbit.symm j),0)=(a,j,l);rw [orbit.apply_symm_apply,Fin.fin_one_eq_zero l]

private theorem edges (u v : Fin 3×Fin 2×Fin 3) :
    (sites u,sites v)∈G.E ↔ u.1≠v.1 ∧ u.2.1=v.2.1 ∧ v.2.2=u.2.2+1 := by
  exact ((mem_twoLayerGraph ..).trans ((by decide +kernel : ∀ u v : Fin 3×Fin 2×Fin 3,
    twoLayerEdge typeE typeL (sites u) (sites v)=true ↔ u.1≠v.1 ∧ u.2.1=v.2.1 ∧ v.2.2=u.2.2+1) u v))

theorem graph_mem (x b y : X p) :
    (rowReadEquiv (cOne .L)).symm ![x,b,y]∈injLabellings (ZMod p) G ↔
      Admissible (chart p b) (chart p x) (chart p y) := by
  let z : Fin 3 × ZMod 6 × Fin 1 → ZMod p := (rowReadEquiv (cOne .L)).symm ![x,b,y]
  let w := ![chart p x,chart p b,chart p y]
  have comp (v : Fin 3×Fin 2×Fin 3) : z (sites v)=w v.1 v.2.1 v.2.2 := by
    rcases v with ⟨a,t,j⟩;fin_cases a <;> rfl
  change z∈injLabellings (ZMod p) (G : OrientedGraph (Fin 3×ZMod 6×Fin 1)) ↔ _
  rw [mem_injLabellings_iff_feasible (G : OrientedGraph (Fin 3×ZMod 6×Fin 1)) z]
  constructor
  · intro H
    refine ⟨fun i j eq=>sites.injective (H.1 _ (mem_univ _) _ (mem_univ _) ((comp i).trans (eq.trans (comp j).symm))),?_⟩
    intro a d ne t j
    simpa only [comp] using H.2 (sites (a,t,j),sites (d,t,j+1)) ((edges _ _).mpr ⟨ne,rfl,rfl⟩) (mem_univ _) (mem_univ _)
  · rintro ⟨hi,H⟩
    constructor
    · intro i _ j _ eq
      obtain ⟨u,rfl⟩ := sites.surjective i
      obtain ⟨v,rfl⟩ := sites.surjective j
      exact congrArg sites (hi ((comp u).symm.trans (eq.trans (comp v))))
    · rintro ⟨i,v⟩ h _ _
      obtain ⟨⟨a,t,j⟩,rfl⟩ := sites.surjective i
      obtain ⟨⟨d,u,k⟩,rfl⟩ := sites.surjective v
      obtain ⟨ne,rfl,rfl⟩ := (edges _ _).mp h
      simpa only [comp] using H a d ne t j

theorem row_eq (n : TailNonempty p) : E n=
    (graphLaw G (n.one .E .L)).map (rowRead (Equiv.refl _) (cOne .L)) := one0E_eq p n .L

open Classical in
theorem row_weight (n : TailNonempty p) (x b y : X p) :
    (E n).weight ![x,b,y]=if Admissible (chart p b) (chart p x) (chart p y) then
      1/((injLabellings (ZMod p) G).card:ℝ) else 0 := by
  rw [row_eq,graph_row_weight G (n.one .E .L) (cOne .L) ![x,b,y]]
  change (if _∈injLabellings (ZMod p) G then _ else _)=_
  split
  next h => exact (ite_eq_left ((graph_mem x b y).mp h)).symm
  next h => exact (ite_eq_right (fun e=>h ((graph_mem x b y).mpr e))).symm

theorem middle_inj (n : TailNonempty p) (b : X p) (hb : (nuOf (E n)).weight b≠0) :
    Function.Injective (fun u : Fin 2×Fin 3=>chart p b u.1 u.2) := by
  have h := graph_middle_injective G (n.one .E .L) (cOne .L) b (by rwa [←row_eq])
  exact fun _ _ eq=>orbit.injective (congrArg Prod.fst (h eq))

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
