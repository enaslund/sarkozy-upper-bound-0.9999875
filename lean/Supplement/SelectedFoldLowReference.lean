module

public import Supplement.SelectedFoldLowPure

/-! An absolute bound for the two-pin matching star on the product law,
followed by the physical injectivity restriction at the selected lower endpoint. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchLow
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.JointRows
  Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Peyre Sarkozy.ExtractionK
open LayerFold (Flat)
open MatchTail (J star_kernel)
variable {p : ℕ} [Fact p.Prime]

theorem product_star (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot) {b : Flat p} (hb : Function.Injective b) :
    PerpBound (blockLaw (sites hp W hb)) (Coll.starKer matchSign) ((1052/100)*(√(p:ℝ))⁻¹) := by
  let ν := sites hp W hb
  let r := (√(p:ℝ))⁻¹
  have hr : 0≤r := by positivity
  have hs (i j : Fin 6) : |D i j|≤1 := by rcases signs false i j with e|e|e <;> simp only [show D i j=(matrix false i j:ℝ) from rfl,e] <;> norm_num
  intro f g hf hg
  have H := pure hp h3 W moving hb f g hf hg
  have M := meanKernelPrime_bound (by omega : p≠2) ν D J (by norm_num [κ,ws] : 0≤κ)
    (by norm_num : (0:ℝ)≤1/1000000) (by norm_num) hs (dens hp W hb) (means hp W hb) f g hf hg
  have nJ : J.card=2 := by decide
  simp only [Fintype.card_fin,nJ,Nat.cast_ofNat] at M
  have total := mul_nonneg hr (mul_nonneg (FiveType.nrm_nonneg (blockLaw ν) f) (FiveType.nrm_nonneg (blockLaw ν) g))
  have K (x y : Flat p) : Coll.starKer matchSign x y=starKernel D J x y := star_kernel h3 x y
  change |kf (blockLaw ν) (Coll.starKer matchSign) f g|≤_
  rw [show (Coll.starKer matchSign : Flat p→Flat p→ℝ)=starKernel D J from funext fun x=>funext fun y=>K x y,kf_eq_bform,
    show (starKernel D J : Flat p→Flat p→ℝ)=_ from funext fun x=>funext fun y=>starKernel_eq_prime ν D J x y,bform_add]
  apply (abs_add_le ..).trans
  apply (add_le_add H M).trans
  change 21/2*r*nrm (blockLaw ν) f*nrm (blockLaw ν) g+
    2*6*2*2^6*((2001/1000)^2)*r*(1/1000000)*nrm (blockLaw ν) f*nrm (blockLaw ν) g≤
    1052/100*r*nrm (blockLaw ν) f*nrm (blockLaw ν) g
  linarith only [total]

theorem strict_star (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot) {b : Flat p} (hb : Function.Injective b) :
    PerpBound (law hp W hb) (Coll.starKer matchSign) ((1053/100)*(√(p:ℝ))⁻¹) := by
  classical
  let ν := sites hp W hb
  let lam := blockLaw ν
  let K := Coll.starKer (F:=ZMod p) matchSign
  have big : (10:ℝ)^14≤p := by exact_mod_cast hp
  have p0 : (0:ℝ)<p := by linarith only [big]
  have prob : 1-1/10^6≤prob lam Function.Injective := by
    have d := Cuts.prob_injective_ge ν (κ:=κ) (fun i t=>by rw [ZMod.card];exact dens hp W hb i t)
    rw [show (Fintype.card (Fin 6)).choose 2=15 by decide,ZMod.card] at d
    have e : (15:ℝ)*κ/(p:ℝ)≤1/10^6 := (div_le_iff₀ p0).mpr (by dsimp only [κ,ws];linarith only [big])
    change _ ≤ prob lam Function.Injective at d
    norm_num only [Nat.cast_ofNat] at d
    rw [←mul_div_assoc] at d
    linarith only [d,e]
  have q : 0<Peyre.prob lam Function.Injective := (by norm_num : (0:ℝ)<1-1/10^6).trans_le prob
  have eq : law hp W hb=Peyre.condLaw lam Function.Injective q := by
    apply FiniteLaw.ext
    intro x
    rw [show (Peyre.condLaw lam Function.Injective q).weight x=_ from Coll.strict_product_weight (A b) (positive hp W hb) q x]
    change (if x∈S b then ((S b).card:ℝ)⁻¹ else 0)=_
    rw [show S b=Coll.strictSet (A b) from strict ..]
  have sk : ∀ f g, lam.expect f=0 → lam.expect g=0 → |Cuts.kernelForm lam lam K f g| ≤
      ((1052/100)*(√(p:ℝ))⁻¹)*nrm lam f*nrm lam g := by
    intro f g i j
    rw [←Restrict.kf_eq_kernelForm]
    exact product_star hp h3 W moving hb f g i j
  rw [eq]
  intro f g hf hg
  rw [Restrict.kf_eq_kernelForm]
  have H := Cuts.restriction_centred_I0 lam lam Function.Injective Function.Injective q q
    (by norm_num : (0:ℝ)<1-1/10^6) prob prob K (by positivity : 0≤(1052/100)*(√(p:ℝ))⁻¹) sk f g hf hg
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (FiveType.nrm_nonneg _ _)
  apply mul_le_mul_of_nonneg_right _ (FiveType.nrm_nonneg _ _)
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<1-1/10^6)]
  linarith only [inv_nonneg.mpr (Real.sqrt_nonneg (p:ℝ))]

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchLow
