module

public import Supplement.SelectedUpperRowFoldTransport

/-! The reserved folded row in matching field E has six strict edges,
from coordinate i of the left row to coordinate j≠i of the right row. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedEdge
open Finset Sarkozy.FiveType Sarkozy.FiveType.TwoCoord Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.TailCorr

abbrev Q := FieldTy.E.Obj × Unit
abbrev X (p : ℕ) := Q→ZMod p
abbrev Y (p : ℕ) := Fin 3→ZMod p
def chart (p : ℕ) : X p ≃ Y p where
  toFun x j := x (j,())
  invFun x j := x j.1
  left_inv _ := rfl
  right_inv _ := rfl

abbrev G := fieldGraph .F .E (Fin 1)
def signs (i j : Fin 3) : ℤ := if i=j then 0 else 1
noncomputable abbrev raw {p : ℕ} [Fact p.Prime] := Sarkozy.JointRows.Coll.rawKer signs (F:=ZMod p)
variable {p : ℕ} [Fact p.Prime]
def edgesOK (x y : Y p) := ∀ i j : Fin 3,i≠j → quadraticChar (ZMod p) (y j-x i)=1
def disjointRows (x y : Y p) := ∀ i j,x i≠y j

private theorem neighbours (j : Fin 3) : ExtractionK.pinNY signs j=univ.erase j := by
  ext i;by_cases h : i=j <;> simp [ExtractionK.pinNY,signs,h]

open Classical in
theorem raw_value (x y : Y p) : raw x y=if disjointRows x y ∧ edgesOK x y then (64:ℝ) else 0 := by
  classical
  unfold raw Sarkozy.JointRows.Coll.rawKer
  by_cases hd : disjointRows x y
  · have hd' : ¬∃i j,x i=y j := fun ⟨i,j,h⟩=>hd i j h
    rw [ite_eq_right hd',one_mul]
    simp only [hd,true_and]
    have factorEq (j i : Fin 3) (hi : i∈univ.erase j) : signs i j=1 := ite_eq_right (mem_erase.mp hi).1
    by_cases h : edgesOK x y
    · rw [ite_eq_left h]
      have e (j : Fin 3) : ExtractionK.pinOmega signs x j (y j)=4 := by
        unfold ExtractionK.pinOmega
        rw [neighbours]
        calc _ = ∏ _i∈(univ:Finset (Fin 3)).erase j,(2:ℝ) := by
                    apply prod_congr rfl
                    intro i hi
                    norm_num [factorEq j i hi,h i j (mem_erase.mp hi).1]
             _ = _ := by norm_num
      norm_num [e]
    · rw [ite_eq_right h]
      obtain ⟨i,j,hi,hbad⟩ := (show ∃ i j,i≠j ∧ quadraticChar (ZMod p) (y j-x i)≠1 by
        by_contra! H
        exact h H)
      have hh := (quadraticChar_dichotomy (sub_ne_zero.mpr (hd i j).symm)).resolve_left hbad
      apply prod_eq_zero (mem_univ j)
      unfold ExtractionK.pinOmega
      rw [neighbours]
      have hm := mem_erase.mpr ⟨hi,mem_univ i⟩
      apply prod_eq_zero hm
      simp [factorEq j i hm,hh]
  · have hd' : ∃i j,x i=y j := by simpa only [disjointRows,not_forall,ne_eq,not_not] using hd
    simp [hd,hd']

private theorem graph_edges (u v : Fin 3 × Fin 3 × Fin 1) :
    (u,v)∈G.E ↔ u.1=0 ∧ v.1=2 ∧ u.2.1≠v.2.1 := by
  exact (by decide +kernel : ∀ a b : Fin 3 × Fin 3 × Fin 1,
    twoLayerEdge typeF typeE a b=true ↔ a.1=0 ∧ b.1=2 ∧ a.2.1≠b.2.1) u v |> fun h=> (mem_twoLayerGraph ..).trans h

theorem full_mem (x b y : X p) :
    (rowReadEquiv (cOne .E)).symm ![x,b,y]∈injLabellings (ZMod p) G ↔
      JInj ![x,b,y] ∧ edgesOK (chart p x) (chart p y) := by
  let z : Fin 3 × Fin 3 × Fin 1 → ZMod p := (rowReadEquiv (cOne .E)).symm ![x,b,y]
  have hi : Function.Injective z ↔ JInj ![x,b,y] := unread_injective_iff (Equiv.refl (Fin 3 × Fin 3 × Fin 1)) (cOne .E) ![x,b,y]
  change z∈injLabellings (ZMod p) (G : OrientedGraph (Fin 3 × Fin 3 × Fin 1)) ↔ _
  rw [mem_injLabellings_iff_feasible (G : OrientedGraph (Fin 3 × Fin 3 × Fin 1)) z]
  constructor
  · intro h
    refine ⟨hi.mp (fun _ _ e=>h.1 _ (mem_univ _) _ (mem_univ _) e),?_⟩
    intro i j hij
    exact h.2 ((0,i,0),(2,j,0)) ((graph_edges _ _).mpr ⟨rfl,rfl,hij⟩) (mem_univ _) (mem_univ _)
  · rintro ⟨hJ,hs⟩
    refine ⟨fun _ _ _ _ eq=>hi.mpr hJ eq,?_⟩
    rintro ⟨⟨a,i,l⟩,⟨d,j,k⟩⟩ hg _ _
    obtain ⟨rfl,rfl,hij⟩ := (graph_edges _ _).mp hg
    exact hs i j hij

omit [Fact p.Prime] in
theorem joint_disjoint (x b y : X p) (hx : JInj ![x,b]) (hy : JInj ![y,b]) :
    JInj ![x,b,y] ↔ disjointRows (chart p x) (chart p y) := by
  constructor
  · intro h i j e
    exact (by decide : (0:Fin 3)≠2) (congrArg Prod.fst (h (a₁:=(0,(i,()))) (a₂:=(2,(j,()))) e))
  · intro h
    refine (inj3_iff x b y).mpr ⟨hx,((inj2_iff y b).mp hy).2.1,?_⟩
    rintro ⟨j,⟨⟩⟩ hj
    obtain ⟨⟨k,i,⟨⟩⟩,_,eq⟩ := mem_image.mp hj
    fin_cases k
    · exact h i j eq
    · exact ((inj2_iff y b).mp hy).2.2 (j,()) (mem_image.mpr ⟨(i,()),mem_univ _,eq⟩)

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedEdge
