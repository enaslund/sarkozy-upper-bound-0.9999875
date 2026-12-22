module

public import Supplement.SelectedUpperRowReservedFoldGeometry
public import Supplement.SelectedUpperRowThinPair
public import Sarkozy.BlockRows.Product

/-! Tensor two independent pinned edge pairs and two independent free sites.
The second edge runs from the right outer triple to the left outer triple. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.FoldProduct
open Finset Sarkozy.PartVLaws Sarkozy.Peyre
variable {T : Type} [Fintype T] [DecidableEq T]
abbrev Tri (T : Type) := Fin 3→T

def pack : (Fin 3→T×T) ≃ Tri T×Tri T where
  toFun z := (![ (z 0).1,(z 1).1,(z 2).2 ],![ (z 2).1,(z 1).2,(z 0).2 ])
  invFun q := ![(q.1 0,q.2 2),(q.1 1,q.2 1),(q.2 0,q.1 2)]
  left_inv z := by funext i; fin_cases i <;> rfl
  right_inv q := by apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

noncomputable def slots (D : FiniteLaw (T×T)) (F : FiniteLaw T) : Fin 3 → FiniteLaw (T×T) := ![D,F.product F,D]
noncomputable def base (D : FiniteLaw (T×T)) (F : FiniteLaw T) := (FiniteLaw.pi (slots D F)).map pack

theorem base_weight (D : FiniteLaw (T×T)) (F : FiniteLaw T) (x y : Tri T) :
    (base D F).weight (x,y)=D.weight (x 0,y 2)*(F.weight (x 1)*F.weight (y 1))*D.weight (y 0,x 2) := by
  rw [base,map_equiv_weight]; change (∏ i,(slots D F i).weight (pack.symm (x,y) i))=_
  rw [Fin.prod_univ_three]; rfl

theorem base_symm (D : FiniteLaw (T×T)) (F : FiniteLaw T) (x y : Tri T) : (base D F).weight (x,y)=(base D F).weight (y,x) := by
  rw [base_weight,base_weight]; ring

omit [DecidableEq T] in
private theorem reversed (D : FiniteLaw (T×T)) {c : ℝ} (h : CorrLe D Prod.fst Prod.snd c) : CorrLe D Prod.snd Prod.fst c := by
  intro f g hf hg
  have a := h g f hg hf
  have e (z : T×T) : f z.2*g z.1=g z.1*f z.2 := mul_comm ..
  rw [show (fun z : T×T => f z.2*g z.1)=_ from funext e]; exact a.trans_eq (by ring)

omit [DecidableEq T] in
private theorem free_corr (F : FiniteLaw T) {c : ℝ} (hc : 0≤c) : CorrLe (F.product F) Prod.fst Prod.snd c := by
  intro f g hf _
  change (F.product F).expect (fun z=>f z.1)=0 at hf
  rw [FiniteLaw.expect_product] at hf
  simp only [FiniteLaw.expect_const] at hf
  rw [FiniteLaw.expect_product_mul,hf,zero_mul,abs_zero]
  positivity

theorem base_corr (D : FiniteLaw (T×T)) (F : FiniteLaw T) {c : ℝ} (hc : 0≤c) (h : CorrLe D Prod.fst Prod.snd c) :
    CorrLe (base D F) Prod.fst Prod.snd c := by
  let l : Fin 3→T×T→T := ![Prod.fst,Prod.fst,Prod.snd]
  let r : Fin 3→T×T→T := ![Prod.snd,Prod.snd,Prod.fst]
  let μ := FiniteLaw.pi (slots D F)
  have hslots (i : Fin 3) : maxCorr (slots D F i) (l i) (r i) ≤ c := by
    apply maxCorr_le_of_corrLe hc
    fin_cases i
    · exact h
    · exact free_corr F hc
    · exact reversed D h
  have HH := corrLe_of_maxCorr_le (Sarkozy.BlockRows.maxCorr_pi_le (slots D F) l r hc hslots)
  intro f g hf hg
  let rev (a : Tri T) : Tri T := ![a 2,a 1,a 0]
  have L (z : Fin 3→T×T) : (fun i => l i (z i))=(pack z).1 := by funext i; fin_cases i <;> rfl
  have R (z : Fin 3→T×T) : rev (fun i => r i (z i))=(pack z).2 := rfl
  simp only [base,FiniteLaw.expect_map] at hf hg ⊢
  have hl : μ.expect (fun z => f (fun i => l i (z i)))=0 := by simp only [L]; exact hf
  have hr : μ.expect (fun z => (g ∘ rev) (fun i => r i (z i)))=0 := by simp only [Function.comp_apply,R]; exact hg
  have B := HH f (g ∘ rev) hl hr
  change |μ.expect (fun z=>f (fun i=>l i (z i))*(g ∘ rev) (fun i=>r i (z i)))|≤
    c*√(μ.expect (fun z=>f (fun i=>l i (z i))^2))*√(μ.expect (fun z=>(g ∘ rev) (fun i=>r i (z i))^2)) at B
  simp only [Function.comp_apply,L,R] at B; exact B

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.FoldProduct
