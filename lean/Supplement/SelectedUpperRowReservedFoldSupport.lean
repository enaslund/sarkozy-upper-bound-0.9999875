module

public import Supplement.SelectedUpperRowReservedFoldPairs
public import Supplement.SelectedUpperRowReservedFoldBox

/-! The full support of the independent pinned law and its relation to
nine distinct physical labels, with the four pinned and two cross edges. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.FoldProduct
open Finset Sarkozy.Labellings Sarkozy.JointRows
variable {p : ℕ} [Fact p.Prime]

def rowOK (b x : Y p) := x 0∈source b ∧ x 1∈freeSet b ∧ x 2∈sink b
def baseOK (b x y : Y p) := rowOK b x ∧ rowOK b y ∧ edge (x 0) (y 2) ∧ edge (y 0) (x 2)
noncomputable abbrev physicalBase (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) :=
  base (pairLaw hp h3 W b) (freeLaw hp b)
noncomputable def atom (b : Y p) : ℝ := ((pairs b).card:ℝ)⁻¹^2*((freeSet b).card:ℝ)⁻¹^2

theorem atom_pos (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) : 0<atom b := by
  have a : (0:ℝ)<(pairs b).card := Nat.cast_pos.mpr (card_pos.mpr (pairs_nonempty hp h3 W b))
  have f : (0:ℝ)<(freeSet b).card := Nat.cast_pos.mpr (card_pos.mpr (free_nonempty hp b))
  unfold atom; positivity

open Classical in
theorem support_weight (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b x y : Y p) :
    (physicalBase hp h3 W b).weight (x,y)=if baseOK b x y then atom b else 0 := by
  rw [base_weight,pair_weight,pair_weight]
  simp only [freeLaw,Coll.unifOn]
  by_cases h : baseOK b x y
  · obtain ⟨⟨x0,x1,x2⟩,⟨y0,y1,y2⟩,xy,yx⟩ := h
    simp only [x0,x1,x2,y0,y1,y2,xy,yx,baseOK,rowOK,true_and,ite_true,atom]; ring
  · rw [ite_eq_right h]
    split_ifs with h0 h1 h2 h3' <;> first | exact (h ⟨⟨h0.1,h1,h3'.2.1⟩,⟨h3'.1,h2,h0.2.1⟩,h0.2.2,h3'.2.2⟩).elim | ring

theorem rowOK_iff (b x : Y p) : rowOK b x ↔ (∀ i,x i∉M b) ∧
    quadraticChar (ZMod p) (b 2-x 0)=1 ∧ quadraticChar (ZMod p) (x 2-b 0)=1 := by
  simp only [rowOK,source,sink,freeSet,mem_compl,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨⟨x0,e0⟩,x1,⟨x2,e2⟩⟩; exact ⟨fun i=>by fin_cases i <;> assumption,e0,e2⟩
  · rintro ⟨H,e0,e2⟩; exact ⟨⟨H 0,e0⟩,H 1,H 2,e2⟩

omit [Fact p.Prime] in
theorem inj_rows (b x y : Y p) : Function.Injective (fun v : Fin 3×Fin 3=>![x,b,y] v.1 v.2) ↔
    Function.Injective x ∧ Function.Injective b ∧ Function.Injective y ∧ (∀ i,x i∉M b) ∧
      (∀ i,y i∉M b) ∧ ∀ i j,x i≠y j := by
  let f := fun v : Fin 3×Fin 3=>![x,b,y] v.1 v.2
  constructor
  · intro H
    have within (a : Fin 3) : Function.Injective (fun i=>f (a,i)) := fun i j eq=>congrArg Prod.snd (@H (a,i) (a,j) eq)
    have cross (a d : Fin 3) (ha : a≠d) (i j : Fin 3) : f (a,i)≠f (d,j) := fun eq=>ha (congrArg Prod.fst (@H (a,i) (d,j) eq))
    refine ⟨within 0,within 1,within 2,?_,?_,cross 0 2 (by decide)⟩
    · intro i hx; obtain ⟨j,_,h⟩ := mem_image.mp hx; exact cross 0 1 (by decide) i j h.symm
    · intro i hy; obtain ⟨j,_,h⟩ := mem_image.mp hy; exact cross 2 1 (by decide) i j h.symm
  · rintro ⟨X,B,Y,H,K,J⟩ ⟨a,i⟩ ⟨d,j⟩ eq
    have XB (i j : Fin 3) : x i≠b j := fun e=>H i (mem_image.mpr ⟨j,mem_univ _,e.symm⟩)
    have YB (i j : Fin 3) : y i≠b j := fun e=>K i (mem_image.mpr ⟨j,mem_univ _,e.symm⟩)
    fin_cases a <;> fin_cases d <;> first | exact Prod.ext rfl (X eq) | exact Prod.ext rfl (B eq) | exact Prod.ext rfl (Y eq) | exact (XB i j eq).elim | exact (XB j i eq.symm).elim | exact (YB i j eq).elim | exact (YB j i eq.symm).elim | exact (J i j eq).elim | exact (J j i eq.symm).elim

theorem admissible_iff (b x y : Y p) (hb : Function.Injective b) : Admissible b x y ↔
    baseOK b x y ∧ Function.Injective x ∧ ¬insideBad y ∧ ¬crossBad x y := by
  rw [inside_iff,not_not]
  constructor
  · rintro ⟨H,e0,e2,f0,f2,h,k⟩
    obtain ⟨I,_,J,A,B,C⟩ := (inj_rows b x y).mp H
    exact ⟨⟨(rowOK_iff ..).mpr ⟨A,e0,e2⟩,(rowOK_iff ..).mpr ⟨B,f0,f2⟩,h,k⟩,I,J,(cross_iff x y (edge_ne h) (edge_ne k)).mpr C⟩
  · rintro ⟨⟨X,Y,h,k⟩,I,J,H⟩
    obtain ⟨A,e0,e2⟩ := (rowOK_iff ..).mp X
    obtain ⟨B,f0,f2⟩ := (rowOK_iff ..).mp Y
    exact ⟨(inj_rows b x y).mpr ⟨I,hb,J,A,B,(cross_iff x y (edge_ne h) (edge_ne k)).mp H⟩,e0,e2,f0,f2,h,k⟩

theorem admissible_swap (b x y : Y p) (hb : Function.Injective b) : Admissible b x y ↔ Admissible b y x := by
  constructor <;> rintro ⟨H,e0,e2,f0,f2,h,k⟩
  · obtain ⟨X,_,Y,A,B,C⟩ := (inj_rows b x y).mp H
    exact ⟨(inj_rows b y x).mpr ⟨Y,hb,X,B,A,fun i j h=>C j i h.symm⟩,f0,f2,e0,e2,k,h⟩
  · obtain ⟨Y,_,X,B,A,C⟩ := (inj_rows b y x).mp H
    exact ⟨(inj_rows b x y).mpr ⟨X,hb,Y,A,B,fun i j h=>C j i h.symm⟩,f0,f2,e0,e2,k,h⟩

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.FoldProduct
