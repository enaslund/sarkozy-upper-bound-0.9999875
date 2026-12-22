module

public import Supplement.SelectedOrdinaryMarginalRow
public import Sarkozy.JointRows.StarTermBounds

/-! A quadratic product error has one bounded factor and one square-integrable fluctuation. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
open Finset Sarkozy.PartVLaws Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.Labellings

private theorem product_prefix (u : I→ℝ) {z : ℝ} (z0 : 0≤z) (z1 : z≤1/2000)
    (h : ∀i,|u i-1|≤z) (T : Finset I) : |(∏i∈T,u i)-1| ≤ T.card*((51/50)*z) := by
  have rough (S : Finset I) : |(∏i∈S,u i)-1|≤24*z := by
    have H := Star.abs_prod_one_add_sub_one_le S (fun i=>u i-1) (β:=z) (fun i _=>h i)
    simp only [add_sub_cancel] at H
    have d := pow_le_pow_right₀ (by linarith only [z0] : 1≤1+z) (show S.card≤12 from (card_le_univ _).trans_eq (by decide))
    have t := one_add_pow_le z0 12 (by push_cast;linarith only [z1])
    push_cast at t
    linarith only [H,d,t]
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j T hj ih =>
    rw [prod_insert hj,card_insert_of_notMem hj,Nat.cast_add_one]
    let P := ∏i∈T,u i
    have up : |P|≤51/50 := by
      have e := abs_add_le (P-1) 1
      rw [sub_add_cancel,abs_one] at e
      have m : |P-1|≤24*z := rough T
      linarith only [e,m,z1]
    change |u j*P-1|≤_
    rw [show u j*P-1=(u j-1)*P+(P-1) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    have a := mul_le_mul (h j) up (abs_nonneg _) z0
    change |P-1|≤_ at ih
    linarith only [ih,a]

theorem linear_L2 {X : Type*} [Fintype X] [DecidableEq X] (μ : FiniteLaw X) (u : I→X→ℝ)
    {z h : ℝ} (z0 : 0≤z) (z1 : z≤1/2000) (h0 : 0≤h)
    (pt : ∀x,μ.weight x≠0 → ∀i,|u i x-1|≤z) (nr : ∀i,nrm μ (fun x=>u i x-1)≤h) :
    nrm μ (fun x=>(∏i,u i x)-1-∑i,(u i x-1))≤68*z*h := by
  let P := fun (T : Finset I) x=>∏i∈T,u i x
  let R := fun (T : Finset I) x=>P T x-1-∑i∈T,(u i x-1)
  have H (T : Finset I) : nrm μ (R T) ≤ (51/100)*(T.card:ℝ)*(T.card-1)*z*h := by
    induction T using Finset.induction_on with
    | empty =>
      have zero : R ∅=fun _=>0 := funext (fun x=>by simp [R,P])
      rw [zero];simp
      exact nrm_le_of_abs_le μ _ (by norm_num) (fun _ _=>by norm_num)
    | @insert i T hi ih =>
      let U := fun x=>(P T x-1)*(u i x-1)
      have eq : R (insert i T)=fun x=>R T x+U x := by
        funext x
        simp only [R,P,U,prod_insert hi,sum_insert hi]
        ring
      have B : nrm μ U≤(T.card*((51/50)*z))*h := by
        have b0 : 0≤(T.card:ℝ)*((51/50)*z) := by positivity
        have n := nrm_mul_le μ (fun x=>P T x-1) (fun x=>u i x-1) b0 fun x hx=>product_prefix (fun j=>u j x) z0 z1 (pt x hx) T
        exact n.trans (mul_le_mul_of_nonneg_left (nr i) b0)
      rw [eq,card_insert_of_notMem hi,Nat.cast_add_one]
      apply (Cuts.nrm_add_le μ (R T) U).trans
      exact (add_le_add ih B).trans_eq (by ring)
  have e := H univ
  simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at e
  exact e.trans (by nlinarith only [mul_nonneg z0 h0])

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
