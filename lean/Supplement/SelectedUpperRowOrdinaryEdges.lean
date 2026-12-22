module

public import Supplement.SelectedUpperRowReservedEdges

/-! In the ordinary matching field, each of the three sites carries two
layers. The folded graph joins each of the six source labels to the four
target labels at other sites. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryEdge
open Finset Sarkozy.FiveType Sarkozy.FiveType.TwoCoord Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.TailCorr

abbrev Q := FieldTy.E.Obj × ZMod 2
abbrev X (p : ℕ) := Q→ZMod p
abbrev Y (p : ℕ) := Fin 6→ZMod p
def coord : Fin 6 ≃ Q := (finProdFinEquiv (m:=3) (n:=2)).symm.trans (cTwo .E).symm
def chart (p : ℕ) : X p ≃ Y p := rowReindex coord
abbrev G := fieldGraph .F .E (Fin 2)
def signs (i j : Fin 6) : ℤ := if i.val/2=j.val/2 then 0 else 1
noncomputable abbrev raw {p : ℕ} [Fact p.Prime] := Sarkozy.JointRows.Coll.rawKer signs (F:=ZMod p)
variable {p : ℕ} [Fact p.Prime]
def edgesOK (x y : Y p) := ∀ (i j : Fin 6),i.val/2≠j.val/2 → quadraticChar (ZMod p) (y j-x i)=1
def disjointRows (x y : Y p) := ∀ i j,x i≠y j

private theorem signs_spec (j : Fin 6) : (ExtractionK.pinNY signs j).card=4 := by
  exact (by decide +kernel : ∀ j : Fin 6,(ExtractionK.pinNY signs j).card=4) j

open Classical in
theorem raw_value (x y : Y p) : raw x y=if disjointRows x y ∧ edgesOK x y then (2^24:ℝ) else 0 := by
  classical
  unfold raw Sarkozy.JointRows.Coll.rawKer
  by_cases hd : disjointRows x y
  · have hd' : ¬∃i j,x i=y j := fun ⟨i,j,h⟩=>hd i j h
    rw [ite_eq_right hd',one_mul]
    simp only [hd,true_and]
    have mem (i j : Fin 6) : i∈ExtractionK.pinNY signs j ↔ i.val/2≠j.val/2 := by
      by_cases h : i.val/2=j.val/2 <;> simp [ExtractionK.pinNY,signs,h]
    by_cases h : edgesOK x y
    · rw [ite_eq_left h]
      have e (j : Fin 6) : ExtractionK.pinOmega signs x j (y j)=16 := by
        unfold ExtractionK.pinOmega
        calc _ = ∏ _i∈ExtractionK.pinNY signs j,(2:ℝ) := by
                    apply prod_congr rfl
                    intro i hi
                    norm_num [signs,(mem i j).mp hi,h i j ((mem i j).mp hi)]
             _ = _ := by norm_num [signs_spec]
      norm_num [e]
    · rw [ite_eq_right h]
      obtain ⟨i,j,hi,hbad⟩ := (show ∃ i j,i.val/2≠j.val/2 ∧ quadraticChar (ZMod p) (y j-x i)≠1 by
        by_contra! H
        exact h H)
      have hh := (quadraticChar_dichotomy (sub_ne_zero.mpr (hd i j).symm)).resolve_left hbad
      apply prod_eq_zero (mem_univ j)
      unfold ExtractionK.pinOmega
      apply prod_eq_zero ((mem i j).mpr hi)
      simp [signs,hi,hh]
  · have hd' : ∃i j,x i=y j := by simpa only [disjointRows,not_forall,ne_eq,not_not] using hd
    simp [hd,hd']

private theorem graph_edges (u v : Fin 3 × Fin 3 × Fin 2) :
    (u,v)∈G.E ↔ u.1=0 ∧ v.1=2 ∧ u.2.1≠v.2.1 := by
  exact ((mem_twoLayerGraph ..).trans ((by decide +kernel : ∀ a b : Fin 3 × Fin 3 × Fin 2,
    twoLayerEdge typeF typeE a b=true ↔ a.1=0 ∧ b.1=2 ∧ a.2.1≠b.2.1) u v))

theorem full_mem (x b y : X p) :
    (rowReadEquiv (cTwo .E)).symm ![x,b,y]∈injLabellings (ZMod p) G ↔
      JInj ![x,b,y] ∧ edgesOK (chart p x) (chart p y) := by
  let z : Fin 3 × Fin 3 × Fin 2→ZMod p := (rowReadEquiv (cTwo .E)).symm ![x,b,y]
  let e := finProdFinEquiv (m:=3) (n:=2)
  have hi : Function.Injective z ↔ JInj ![x,b,y] := unread_injective_iff (Equiv.refl (Fin 3 × Fin 3 × Fin 2)) (cTwo .E) ![x,b,y]
  have group (q : Fin 3 × Fin 2) : (e q).val/2=q.1.val :=
    (by decide +kernel : ∀ q : Fin 3 × Fin 2,(finProdFinEquiv q).val/2=q.1.val) q
  have X0 (q : Fin 3 × Fin 2) : chart p x (e q)=z (0,q) := by
    change x ((cTwo .E).symm (e.symm (e q)))=x ((cTwo .E).symm q)
    rw [e.symm_apply_apply]
  have Y2 (q : Fin 3 × Fin 2) : chart p y (e q)=z (2,q) := by
    change y ((cTwo .E).symm (e.symm (e q)))=y ((cTwo .E).symm q)
    rw [e.symm_apply_apply]
  change z∈injLabellings (ZMod p) (G : OrientedGraph (Fin 3 × Fin 3 × Fin 2)) ↔ _
  rw [mem_injLabellings_iff_feasible (G : OrientedGraph (Fin 3 × Fin 3 × Fin 2)) z]
  constructor
  · intro H
    refine ⟨hi.mp (fun _ _ eq=>H.1 _ (mem_univ _) _ (mem_univ _) eq),?_⟩
    intro i j
    obtain ⟨u,rfl⟩ := e.surjective i
    obtain ⟨v,rfl⟩ := e.surjective j
    rw [group,group,X0,Y2]
    intro huv
    exact H.2 ((0,u),(2,v)) ((graph_edges _ _).mpr ⟨rfl,rfl,fun eq=>huv (congrArg Fin.val eq)⟩) (mem_univ _) (mem_univ _)
  · rintro ⟨hJ,hs⟩
    refine ⟨fun _ _ _ _ eq=>hi.mpr hJ eq,?_⟩
    rintro ⟨⟨a,u⟩,⟨d,v⟩⟩ hg _ _
    obtain ⟨rfl,rfl,huv⟩ := (graph_edges _ _).mp hg
    have h := hs (e u) (e v) (by rw [group,group];exact fun e'=>huv (Fin.ext e'))
    rwa [X0,Y2] at h

omit [Fact p.Prime] in
theorem joint_disjoint (x b y : X p) (hx : JInj ![x,b]) (hy : JInj ![y,b]) :
    JInj ![x,b,y] ↔ disjointRows (chart p x) (chart p y) := by
  constructor
  · intro h i j e
    exact (by decide : (0:Fin 3)≠2) (congrArg Prod.fst (h (a₁:=(0,coord i)) (a₂:=(2,coord j)) e))
  · intro h
    refine (inj3_iff x b y).mpr ⟨hx,((inj2_iff y b).mp hy).2.1,?_⟩
    intro j hj
    obtain ⟨⟨k,i⟩,_,eq⟩ := mem_image.mp hj
    fin_cases k
    · apply h (coord.symm i) (coord.symm j)
      change x (coord (coord.symm i))=y (coord (coord.symm j))
      rwa [coord.apply_symm_apply,coord.apply_symm_apply]
    · exact ((inj2_iff y b).mp hy).2.2 j (mem_image.mpr ⟨i,mem_univ _,eq⟩)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryEdge
