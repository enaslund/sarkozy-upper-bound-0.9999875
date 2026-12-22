module

public import Sarkozy.JointRows.StarEquiv
public import Supplement.SelectedUpperRowLayerFoldPure
public import Supplement.SelectedUpperRowLayerFoldMean

/-! The full centered star for the eighteen-edge reserved layer-field fold
on its coordinate product law, including the six-site mean terms. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV
open Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

theorem product_star (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : LayerCycles.Y p)
    (hb : Function.Injective (fun v : I=>b v.1 v.2)) :
    PerpBound (blockLaw (coord hp h3 W b hb)) (starKernel D J) ((1543/100)*(√(p:ℝ))⁻¹) := by
  let ν := coord hp h3 W b hb
  let κ : ℝ := 4001/1000
  let r := (√(p:ℝ))⁻¹
  have hd (i : I) (a : ZMod p) : (ν i).weight a≤κ/p := LayerCycles.coord_density hp h3 W b hb i.1 i.2 a
  have hs (i j : I) : |D i j|≤1 := by dsimp only [D,coeff];split <;> norm_num
  have hr : 0≤r := by dsimp only [r];positivity
  have hR : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  intro f g hf hg
  have h := pure hp h3 W b hb f g hf hg
  have mean := meanKernelPrime_bound (by omega : p≠2) ν D J (by norm_num : 0≤κ)
    (by positivity : 0≤10*r) (by linarith : 10*r≤1) hs hd
    (fun i j=>coord_mean hp h3 W b hb i.1 j.1 i.2 j.2) f g hf hg
  have nI : Fintype.card I=6 := by decide
  have nJ : J.card=57 := by decide
  simp only [nI,nJ,Nat.cast_ofNat] at mean
  have price : Star.eStar (√5) (√6)≤3812/1000 := by
    unfold Star.eStar
    norm_num only [Real.sq_sqrt (by norm_num : 0≤(5:ℝ)),Real.sq_sqrt (by norm_num : 0≤(6:ℝ))]
    have a : √(5:ℝ)≤2237/1000 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
    have q : √((5:ℝ)+4*6)≤5386/1000 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
    linarith
  have pq : κ*Star.eStar (√5) (√6)+(2*6*57*2^6*κ)*(10*r)≤1543/100 := by
    dsimp only [κ];linarith only [hR,price]
  rw [kf_eq_bform, show (starKernel D J : (I→ZMod p)→(I→ZMod p)→ℝ)=_ from
    funext fun x=>funext fun y=>starKernel_eq_prime ν D J x y,bform_add]
  apply (abs_add_le ..).trans
  apply (add_le_add h mean).trans
  have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pq hr)
    (FiveType.nrm_nonneg (blockLaw ν) f)) (FiveType.nrm_nonneg (blockLaw ν) g)
  change (κ*r*Star.eStar (√5) (√6)*_ * _ + 2*6*57*2^6*κ*r*(10*r)*_ * _)≤(1543/100)*r*nrm (blockLaw ν) f*nrm (blockLaw ν) g
  linarith only [H]

abbrev order : I≃Fin 6 := LayerCycles.orbit

def sign (i j : Fin 6) : ℤ := coeff (order.symm i) (order.symm j)

theorem kernel_eq (h3 : p%4=3) (x y : I→ZMod p) :
    starKernel D J x y = Coll.starKer sign (x ∘ order.symm) (y ∘ order.symm) := by
  rw [starKer_eq_starKernel h3 sign (fun i j=>by dsimp only [sign,coeff];split <;> simp)]
  exact starKernel_equiv order.symm D x y

theorem selected_reference (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : LayerCycles.Y p)
    (hb : Function.Injective (fun v : I=>b v.1 v.2)) :
    PerpBound (blockLaw (coord hp h3 W b hb))
      (fun x y=>Coll.starKer sign (x ∘ order.symm) (y ∘ order.symm)) ((1543/100)*(√(p:ℝ))⁻¹) := by
  simpa only [←kernel_eq h3] using product_star hp h3 W b hb

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold
