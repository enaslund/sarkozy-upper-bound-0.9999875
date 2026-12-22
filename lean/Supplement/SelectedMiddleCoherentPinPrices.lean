module

public import Supplement.SelectedMiddleCoherentPinSingles

/-! Single- and multiple-collision prices for the terminal chamber. The
single-pin accounting uses the exact two private orientations. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Pin
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Sarkozy.PartV Sarkozy.PartV.CoherentDictionary Sarkozy.Extraction Protected.Features.Schur.Uniform
variable {p : ℕ} [Fact p.Prime]

private theorem price_sum {Q : ℝ} (hm : quadraticChar (ZMod p) (-1)= -1)
    (x : Full p) (a b : ℝ) :
    Q⁻¹*(∑ i, ∑ j, (price i j:ℝ)*collisionAlphaTilde G6 D20Z (labels x) i j*(if i∈balancedPair then b else a))=
      1010*(balancedA Q x+balancedC Q x)*a+558*balancedB Q x*b := by
  simp only [balancedAlpha_eq hm]
  norm_num [Fin.sum_univ_six,price,balancedPair,balancedIncident,labels,emb,
    balancedA,balancedC,balancedB,Fin.sum_univ_four,Kz_four]
  ring

private theorem single_poly {r : ℝ} (h : Range r) :
    16160*(1+(5*r+96*r^2))^2*(1+(17*r+192*r^2))^3+
      17856*(1+(r+48*r^2))*(1+(5*r+96*r^2))^2*(1+(17*r+192*r^2))^2
        ≤ 34600*(1-r-24*r^2)^4*(1-6*r^2)^2 := by interval_polynomial

private theorem multiple_poly {r : ℝ} (h : Range r) :
    (1+(17*r+192*r^2))^6*(3712*r^2+81920*r^4+1245184*r^6+12582912*r^8+67108864*r^10)
      ≤ (1/3)*(1-r-24*r^2)^4*(1-6*r^2)^2 := by interval_polynomial

theorem single_price (hp : 2^24≤p) (h3 : p%4=3) (x : Full p) (hx : Avoid x) :
    singleCost (labels x) ≤ 34600*(p:ℝ)⁻¹ := by
  let Q := (p:ℝ)
  let q := Q⁻¹
  let r := rad p
  let v := fun j => 1+Ec r q j
  let a := v 3^2*v 4^3
  let b := v 2*v 3^2*v 4^2
  have hQ : 0<Q := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hm := JointRows.PaleyGauss.chi_neg_one h3
  have h64 : (64:ℝ)≤Q := by dsimp only [Q]; exact_mod_cast (show 64≤p by omega)
  have hL : 0<Lamc r q := balanced_Lamc_pos h64
  have e (i j : Fin 6) : (price i j:ℝ)*collisionAlphaTilde G6 D20Z (labels x) i j*extProduct Q i j =
      (price i j:ℝ)*collisionAlphaTilde G6 D20Z (labels x) i j*(if i∈balancedPair then b else a) := by
    by_cases hg : collisionGamma G6 D20Z i j
    · unfold extProduct
      simp only [balanced_Ec hQ]
      exact congrArg _ (balanced_product v i j hg)
    · rw [show collisionAlphaTilde G6 D20Z (labels x) i j=0 from ite_eq_right hg]; simp
  have es : singleCost (labels x)=(Lamc r q)⁻¹*(1010*(balancedA Q x+balancedC Q x)*a+558*balancedB Q x*b) := by
    unfold singleCost; change (Q*collisionLint G6 Q 6)⁻¹*(∑ i, ∑ j, _)=_
    rw [←price_sum (Q:=Q) hm x a b,mul_inv,balanced_Lint hQ,mul_comm Q⁻¹,mul_assoc]
    congr 2
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => e i j))
  have a0 : 0≤a := by dsimp only [a,v]; positivity [balanced_Ec_nonneg hQ 4]
  have b0 : 0≤b := by dsimp only [b,v]; positivity [balanced_Ec_nonneg hQ 2]
  have ha := mul_le_mul_of_nonneg_right (balancedAC_le hQ x hx) a0
  have hb := mul_le_mul_of_nonneg_right (balancedB_le hm hQ x) b0
  rw [es,inv_mul_eq_div,div_le_iff₀ hL]
  have comb : 1010*(balancedA Q x+balancedC Q x)*a+558*balancedB Q x*b ≤ q*(16160*a+17856*b) := by
    dsimp only [q]; linarith only [ha,hb]
  apply comb.trans
  have d := primeRange hp
  have gate := single_poly d.radius
  have pEq : q=r^2 := rad_sq
  change q*(16160*a+17856*b) ≤ 34600*q*Lamc r q
  rw [mul_right_comm (34600:ℝ),mul_comm _ q]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hQ.le)
  dsimp only [a,b,v]
  rw [Ec_two,Ec_three,Ec_four,pEq]
  simpa only [r,rad,Lamc,mul_assoc] using gate

theorem multiple_row (hp : 2^24≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) G6).Nonempty) (x : Fin 6→ZMod p) (hx : x∈injLabellings (ZMod p) G6) :
    (graphLaw G6 hn).expect (collisionKernel2 D20Z x) ≤ (1/3)*(p:ℝ)⁻¹ := by
  have h64 : (64:ℝ)≤Fintype.card (ZMod p) := by rw [ZMod.card]; exact_mod_cast (show 64≤p by omega)
  have hm := JointRows.PaleyGauss.chi_neg_one h3
  have h := collision_rowSum2_signed_incident_le w G6 D20Z balanced_signs hm hn (show Fintype.card (Fin 6)≤6 by simp)
    (SanityX1.coarseError_G6_lt h64) piVal pi_val_spec x hx
  have av := (labels_mem (toHalf x hx)).mp (by rwa [labels_toHalf])
  have H := balanced_incident2_le hm h64 (toHalf x hx) av piVal
  rw [labels_toHalf] at H
  apply (h.trans H).trans
  let r := rad p
  let q := (p:ℝ)⁻¹
  rw [ZMod.card] at h64 ⊢
  have hL : 0<Lamc r q := balanced_Lamc_pos h64
  change (Lamc r q)⁻¹*Uc r q*(Pc q-96*q) ≤ 1/3*q
  rw [mul_assoc,inv_mul_eq_div,div_le_iff₀ hL]
  have hc := multiple_poly (primeRange hp).radius
  have hq : q=r^2 := rad_sq
  unfold Uc Pc Lamc
  rw [Ec_four,hq]
  have p0 : 0≤r^2 := sq_nonneg _
  have c := mul_le_mul_of_nonneg_right hc p0
  dsimp only [r,rad] at c ⊢
  linarith only [c]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Pin
