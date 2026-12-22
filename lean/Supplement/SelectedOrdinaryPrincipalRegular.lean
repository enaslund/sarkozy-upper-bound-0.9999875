module

public import Supplement.SelectedOrdinaryPrincipalPrices
public import Supplement.SelectedOrdinaryPrincipalLeaves
public import Supplement.SelectedOrdinaryPrincipalStrict

/-! Sharp variance on all nonempty exterior coordinates, followed by
restriction to the actual injective exterior law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.ExtractionK Sarkozy.JointRows
  Sarkozy.JointRows.StarOps Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

theorem piece (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (hW : Target.Weil)
    (moving : Target.MovingRoot) {b : Flat p} (hb : Function.Injective b) {T : Finset I} (ne : T.Nonempty) :
    let ν := Base.sites hp W hb
    let r := (√(p:ℝ))⁻¹
    nrm (blockLaw ν) (wOp ν T (ideal b T))^2≤r^2*((1+3210*r)*(squareMass T:ℝ)+(257*r)*errorWeight T) := by
  intro ν r
  have a : (0:ℝ)≤pinMass T := by exact_mod_cast pinMass_nonneg T
  have q : (0:ℝ) ≤ squareMass T := by exact_mod_cast squareMass_nonneg T
  have m : (pinMass T:ℝ)≤16*(absMass T:ℝ) := by exact_mod_cast pinMass_le T
  have rn : 0≤r := by positivity
  have rr : r≤1/10^7 := Base.rate hp
  have pay (d : ℝ) (e : d*(absMass T:ℝ)^2≤errorWeight T) :
      r^2*((1+3210*r)*(squareMass T:ℝ)+(257*r)*(d*(absMass T:ℝ)^2))≤
        r^2*((1+3210*r)*(squareMass T:ℝ)+(257*r)*errorWeight T) :=
    mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left e (by positivity)) _) (sq_nonneg r)
  by_cases sm : T.card≤2
  · have initial:=low hp W moving hb ne sm
    apply initial.trans
    apply (price_one (u:=11) (d:=2833) rn rr (by norm_num) (by norm_num) q a m).trans
    apply pay;unfold errorWeight;rw [ite_eq_left sm]
    linarith only [sq_nonneg (absMass T:ℝ)]
  · have initial:=high hp h3 W hb (Nat.lt_of_not_ge sm) (ideal b T)
    have Wt := ideal_norm hp hW hb T
    have sb : 0≤(1+κ*(200*r))*r^2 := by dsimp [κ,c];positivity
    apply (initial.trans (mul_le_mul_of_nonneg_left Wt sb)).trans
    rw [show κ*(200*r)=((κ*200)*r) by ring]
    apply (price_one (u:=κ*200) (d:=9) rn rr (by norm_num [κ,c]) (by norm_num) q a m).trans
    apply pay;unfold errorWeight;rw [ite_eq_right sm,add_zero]

theorem product_regular (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (hW : Target.Weil)
    (moving : Target.MovingRoot) {b : Flat p} (hb : Function.Injective b) :
    let ν := Base.sites hp W hb
    let r := (√(p:ℝ))⁻¹
    nrm (blockLaw ν) (fun x=>∑T∈supports,wOp ν T (ideal b T) x)≤(1634381/10000+5900000*r)*r := by
  intro ν r
  have rn : 0≤r := by positivity
  apply (sq_le_sq₀ (FiveType.nrm_nonneg ..) (by positivity)).mp
  rw [orthogonal]
  have sq : (∑T∈supports,(squareMass T:ℝ))≤26712 := by exact_mod_cast total_square
  apply (sum_le_sum (s:=supports) (fun T h=>piece hp h3 W hW moving hb
    (T:=T) (nonempty_iff_ne_empty.mpr (mem_erase.mp h).1))).trans
  simp only [←mul_sum,sum_add_distrib]
  apply le_trans _ (final_price rn)
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left sq (by positivity))
    (mul_le_mul_of_nonneg_left summed_error (by positivity))) (sq_nonneg r)

theorem strict_regular (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (hW : Target.Weil)
    (moving : Target.MovingRoot) {b : Flat p} (hb : Function.Injective b) :
    let ν := Base.sites hp W hb
    let r := (√(p:ℝ))⁻¹
    nrm (Base.law hp W hb) (fun x=>∑T∈supports,wOp ν T (ideal b T) x)≤(1634381/10000+6000000*r)*r := by
  intro ν r
  have rn : 0≤r := by positivity
  have rate := mul_le_mul_of_nonneg_right (Base.rate hp) (sq_nonneg r)
  apply ((strict_norm hp W hb _).trans (mul_le_mul_of_nonneg_left (product_regular hp h3 W hW moving hb) (by positivity))).trans
  change (1+r)*((1634381/10000+5900000*r)*r)≤_
  change r*r^2≤(1/10^7)*r^2 at rate
  nlinarith only [rate,sq_nonneg r]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
