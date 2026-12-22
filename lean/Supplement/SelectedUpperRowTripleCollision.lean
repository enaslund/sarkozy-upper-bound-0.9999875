module

public import Supplement.SelectedUpperRowPathReference
public import Sarkozy.JointRows.CollBridge

/-! A uniform triple law with one-coordinate atom bounds pays at most
nine coordinate collisions times the absolute kernel bound. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.TripleCollision
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.ExtractionK Sarkozy.Labellings Sarkozy.Peyre
open Sarkozy.JointRows.StarOps (expect_finset_sum)
open ReservedFold
open ReservedFold.FoldProduct (mark mark_nonneg mark_exists)
variable {p : ℕ} [Fact p.Prime]
abbrev Y (p : ℕ) := Fin 3 → ZMod p

private def overlap (x y : Y p) := ∃ i j,x i=y j

omit [Fact p.Prime] in
private theorem overlap_swap (x y : Y p) : overlap x y ↔ overlap y x := by
  constructor <;> rintro ⟨i,j,h⟩ <;> exact ⟨j,i,h.symm⟩

private theorem cross_mass (η : FiniteLaw (Y p)) (c : ℝ)
    (site : ∀ (j : Fin 3) (u : ZMod p), η.expect (fun y=>mark (y j=u)) ≤ c) (x : Y p) :
    η.expect (fun y=>mark (overlap x y)) ≤ 9*c := by
  have pt (y : Y p) : mark (overlap x y)≤∑ i,∑ j,mark (y j=x i) := by
    have h : overlap x y ↔ ∃ i j,y j=x i := by simp only [overlap,eq_comm]
    rw [propext h]
    exact (mark_exists _).trans (sum_le_sum fun i _=>mark_exists _)
  apply (η.expect_mono pt).trans
  simp_rw [expect_finset_sum]
  apply le_trans (sum_le_sum fun i _=>sum_le_sum fun j _=>site j (x i)) ?_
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

theorem uniform_form (η : FiniteLaw (Y p)) (S : Finset (Y p)) (D : Fin 3 → Fin 3 → ℤ)
    (hS : ∀ x, η.weight x = if x∈S then ((S.card:ℝ))⁻¹ else 0)
    (c : ℝ) (c0 : 0≤c) (site : ∀ (j : Fin 3) (u : ZMod p), η.expect (fun y=>mark (y j=u)) ≤ c) :
    FormBound η (pinKer D) (512*(9*c)) := by
  let K := @pinKer (ZMod p) _ _ _ _ D
  let C := 512*(9*c)
  have hc : 0≤C := by dsimp only [C];positivity
  have avg (f : Y p→ℝ) : ∑ y ∈ S, f y/(S.card:ℝ)=η.expect f := by
    unfold FiniteLaw.expect
    simp only [hS,ite_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
    apply sum_congr rfl;intro y _;rw [div_eq_mul_inv,mul_comm]
  have cost (x : Y p) : η.expect (fun y=>512*mark (overlap x y)) ≤ C := by
    rw [FiniteLaw.expect_const_mul]
    exact mul_le_mul_of_nonneg_left (cross_mass η c site x) (by norm_num)
  have row (x : Y p) : ∑ y ∈ S,K x y/(S.card:ℝ)≤C := by
    rw [avg]; exact (η.expect_mono (kernel_le _ x)).trans (cost x)
  have col (y : Y p) : ∑ x ∈ S,K x y/(S.card:ℝ)≤C := by
    rw [avg]; apply le_trans (η.expect_mono (g:=fun x=>512*mark (overlap y x)) ?_) (cost y)
    intro x; rw [overlap_swap y x]; exact kernel_le _ x y
  have H := Influence.opBound_schur (A:=fun x y=>K x y/(S.card:ℝ))
    (fun x y=>div_nonneg (pinKer_nonneg _ x y) (Nat.cast_nonneg _)) hc hc (fun x _=>row x) (fun y _=>col y)
  rw [Real.sqrt_mul_self hc] at H
  exact Coll.formBound_of_opBound η S hS K hc H

end Sarkozy.RecordInduction.UpperPrime.JointRows.TripleCollision
