module

public import Supplement.SelectedUpperRowLayerMiddleCells

/-! Quadratic error after multiplying the six conditional columns. The
degree-dependent cell estimates allow the second-order term to retain
the binomial coefficient 15. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Middle
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.JointRows
open LayerCycles (Y)
open Marginal (Sites column sites ratio)
variable {p : ℕ} [Fact p.Prime]

theorem product_error (u : Fin 6→ℝ) {z : ℝ} (z0 : 0≤z) (h : ∀j,|u j-1|≤z)
    (L : Finset (Fin 6)) : |(∏i∈L,u i)-1-∑i∈L,(u i-1)|≤(1+z)^L.card-1-L.card*z := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert i L hi ih =>
    let P := ∏j∈L,u j
    let T := ∑j∈L,(u j-1)
    have dev := Star.abs_prod_one_add_sub_one_le L (fun j=>u j-1) (β:=z) (fun j _=>h j)
    simp only [add_sub_cancel] at dev
    change |P-1|≤_ at dev
    rw [prod_insert hi,sum_insert hi,card_insert_of_notMem hi,Nat.cast_add_one,pow_succ]
    change |u i*P-1-((u i-1)+T)|≤_
    rw [show u i*P-1-((u i-1)+T)=(P-1-T)+(u i-1)*(P-1) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    change |P-1-T|≤_ at ih
    linarith only [ih,mul_le_mul (h i) dev (abs_nonneg _) z0]

private theorem price {z : ℝ} (z0 : 0≤z) (z1 : z≤1/10000) :
    (1+z)^6-1-6*z≤(1501/100)*z^2 := by
  have h3 := pow_le_pow_left₀ z0 z1 3
  have h2 := pow_le_pow_left₀ z0 z1 2
  have h4 := pow_le_pow_left₀ z0 z1 4
  have h : 15+20*z+15*z^2+6*z^3+z^4≤1501/100 := by linarith only [h3,h2,h4,z1]
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg z)]

theorem nonlinear (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (unc b)) (x : Flat p) (hx : x∈S b) (s : Exterior.Sign)
    (hs : ∀i j,s i j=0 ∨ s i j=1 ∨ s i j= -1) {k : ℕ} (hk : k=2 ∨ k=3)
    (edges : (Coll.pairSet s).card=6*k) (degree : ∀j,(pinNY s j).card=k) :
    |kone (flatRef hp h3 W b hb) (Coll.rawKer s) x-1-∑j,(column (sites hp h3 W b hb) s x j-1)|≤
      (1940+1501/100*(gradedA (2+k)+1/10)^2)/(p:ℝ) := by
  let r := (√(p:ℝ))⁻¹
  let c := gradedA (2+k)+1/10
  let u := ratio b x s
  have r1 : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have r0 : 0≤r := by positivity
  have C : 0≤c ∧ c≤35 := by rcases hk with rfl|rfl <;> norm_num [c,gradedA]
  have z0 := mul_nonneg C.1 r0
  have z1 : c*r≤1/10000 := (mul_le_mul C.2 r1 r0 (by norm_num)).trans (by norm_num)
  have H := product_error u z0 (fun j=>ratio_close hp h3 W b hb x hx s hs j hk (degree j)) univ
  simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at H
  apply (Marginal.column_remainder hp h3 W b hb x hx s hs (by omega) edges degree).trans
  apply (add_le_add le_rfl (H.trans (price z0 z1))).trans
  have inv : (p:ℝ)⁻¹=r^2 := by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  change 1940/(p:ℝ)+1501/100*(c*r)^2≤(1940+1501/100*c^2)/p
  simp only [div_eq_mul_inv,inv]
  ring_nf
  exact le_rfl

theorem cost (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (unc b)) (x : Flat p) (hx : x∈S b) :
    let μ := flatRef hp h3 W b hb
    let d := Marginal.diff (sites hp h3 W b hb)
    |(kone μ (Coll.rawKer sign) x-kone μ (Coll.rawKer matchSign) x)-d x|≤23000/(p:ℝ) := by
  intro μ d
  let L := fun s=>∑j,(column (sites hp h3 W b hb) s x j-1)
  have f := nonlinear hp h3 W b hb x hx sign (by decide +kernel) (k:=3)
    (by decide) (by decide +kernel) (by decide +kernel)
  have e := nonlinear hp h3 W b hb x hx matchSign (by decide +kernel) (k:=2)
    (by decide) (by decide +kernel) (by decide +kernel)
  have de : d x=L sign-L matchSign := by simp only [d,Marginal.diff,L,←sum_sub_distrib,sub_sub_sub_cancel_right]
  rw [de,show (kone μ (Coll.rawKer sign) x-kone μ (Coll.rawKer matchSign) x)-(L sign-L matchSign)=
    (kone μ (Coll.rawKer sign) x-1-L sign)-(kone μ (Coll.rawKer matchSign) x-1-L matchSign) by ring]
  apply (abs_sub ..).trans
  apply (add_le_add f e).trans
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  norm_num [gradedA]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Middle
