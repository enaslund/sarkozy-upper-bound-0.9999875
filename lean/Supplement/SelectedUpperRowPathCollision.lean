module

public import Supplement.SelectedUpperRowPathReference
public import Sarkozy.JointRows.CollBridge

/-! On the pinned injective triple law each single label has mass at most
6/p. A collision requires one of nine cross-coordinate equalities. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.ExtractionK Sarkozy.Labellings Sarkozy.Peyre
open Sarkozy.JointRows.StarOps (expect_finset_sum)
open FoldProduct (mark mark_nonneg mark_exists)
variable {p : ℕ} [Fact p.Prime]

theorem reference_site (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) (j : Fin 3) (t : ZMod p) :
    (ref hp h3 W b).expect (fun y=>mark (y j=t))≤6/(p:ℝ) := by
  let m := iid hp h3 W b
  let I := fun y : Y p=>y∈support b
  have hP : 0<prob m I := reference_pos hp h3 W b
  have hbig : (10:ℝ)^14≤p := by exact_mod_cast hp
  have hp0 : (0:ℝ)<p := by linarith
  have P : (5/6:ℝ)≤prob m I := by
    apply le_trans ?_ (reference_mass hp h3 W b)
    have : 15/(p:ℝ)≤1/6 := by rw [div_le_iff₀ hp0];linarith
    linarith
  rw [reference_cond,Cuts.expect_condLaw,div_le_iff₀ hP]
  have E : m.expect (fun y=>mark (y j=t))=(coord hp h3 W b j).weight t := by
    rw [show m=FoldProduct.box _ _ _ from iid_box hp h3 W b,FoldProduct.box_expect]
    fin_cases j <;> dsimp <;> simp only [FiniteLaw.expect_const,FoldProduct.expect_mark]
  apply le_trans (m.expect_mono (g:=fun y=>mark (y j=t)) (fun y=>?h)) ?_
  case h =>
    by_cases hy : I y
    · rw [ind_of_pos hy,one_mul]
    · rw [ind_of_neg hy,zero_mul]; apply mark_nonneg
  rw [E]
  apply (coord_cap hp h3 W b j t).trans
  calc 5/(p:ℝ) = 6/(p:ℝ)*(5/6) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left P (by positivity)

private def overlap (x y : Y p) := ∃ i j,x i=y j

omit [Fact p.Prime] in
private theorem overlap_swap (x y : Y p) : overlap x y ↔ overlap y x := by
  constructor <;> rintro ⟨i,j,h⟩ <;> exact ⟨j,i,h.symm⟩

private theorem cross_mass (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b x : Y p) :
    (ref hp h3 W b).expect (fun y=>mark (overlap x y)) ≤ 54/(p:ℝ) := by
  let η := ref hp h3 W b
  have pt (y : Y p) : mark (overlap x y)≤∑ i,∑ j,mark (y j=x i) := by
    have h : overlap x y ↔ ∃ i j,y j=x i := by simp only [overlap,eq_comm]
    rw [propext h]
    exact (mark_exists _).trans (sum_le_sum fun i _=>mark_exists _)
  apply (η.expect_mono pt).trans
  simp_rw [expect_finset_sum]
  apply le_trans (sum_le_sum fun i _=>sum_le_sum fun j _=>reference_site hp h3 W b j (x i)) ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring_nf; rfl

private theorem kernel_le (D : Fin 3→Fin 3→ℤ) (x y : Y p) :
    pinKer D x y ≤ 512*mark (overlap x y) := by
  have ht (j : Fin 3) : pinOmega D x j (y j)≤8 := by
    apply le_trans (prod_le_prod₀ (g:=fun _:Fin 3=>(2:ℝ)) (fun i _=>(pin_one_add_chi _).1)
      (fun i _=>(pin_one_add_chi _).2)) ?_
    rw [prod_const]; apply le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
      (show (pinNY D j).card≤3 by simpa using (card_le_univ (pinNY D j)))) (by norm_num)
  have H := prod_le_prod₀ (s:=univ) (g:=fun _:Fin 3=>(8:ℝ)) (fun j _=>pinOmega_nonneg D x j (y j)) (fun j _=>ht j)
  norm_num only [prod_const,card_univ,Fintype.card_fin] at H
  unfold pinKer FoldProduct.mark overlap
  split <;> simp_all

theorem collision (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) (s : Bool) :
    FormBound (ref hp h3 W b) (pinKer (sign s)) (50000*(√(p:ℝ))⁻¹^2) := by
  let η := ref hp h3 W b
  let S := support b
  let K := @pinKer (ZMod p) _ _ _ _ (sign s)
  let c : ℝ := 50000*(√(p:ℝ))⁻¹^2
  have hc : 0≤c := by dsimp only [c];positivity
  have avg (f : Y p→ℝ) : ∑ y ∈ S, f y/(S.card:ℝ)=η.expect f := by
    unfold FiniteLaw.expect
    simp only [η,ref_weight,ite_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
    apply sum_congr rfl;intro y _;rw [div_eq_mul_inv,mul_comm]
  have cost (x : Y p) : η.expect (fun y=>512*mark (overlap x y)) ≤ c := by
    rw [FiniteLaw.expect_const_mul]
    apply (mul_le_mul_of_nonneg_left (cross_mass hp h3 W b x) (by norm_num : (0:ℝ)≤512)).trans
    dsimp only [c]
    rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
    have h := inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) p)
    rw [div_eq_mul_inv];linarith
  have row (x : Y p) : ∑ y ∈ S,K x y/(S.card:ℝ)≤c := by
    rw [avg]; exact (η.expect_mono (kernel_le _ x)).trans (cost x)
  have col (y : Y p) : ∑ x ∈ S,K x y/(S.card:ℝ)≤c := by
    rw [avg]; apply le_trans (η.expect_mono (g:=fun x=>512*mark (overlap y x)) ?_) (cost y)
    intro x; rw [overlap_swap y x]; exact kernel_le _ x y
  have H := Influence.opBound_schur (A:=fun x y=>K x y/(S.card:ℝ))
    (fun x y=>div_nonneg (pinKer_nonneg _ x y) (Nat.cast_nonneg _)) hc hc (fun x _=>row x) (fun y _=>col y)
  rw [Real.sqrt_mul_self hc] at H
  exact Coll.formBound_of_opBound η S (ref_weight hp h3 W b) K hc H

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
