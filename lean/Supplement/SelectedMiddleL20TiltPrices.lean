module

public import Supplement.SelectedMiddleL20TiltErrors

/-! Explicit scalar majorants for the true individual-square errors. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
open Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Labellings Sarkozy.Recentering
open Sarkozy.PositiveRoots.CoherentFrame
open Protected.Features.Schur.Uniform
open Protected.PrivatePin (fullLaw)

private theorem D_poly {r : ℝ} (h : Range r) :
    32*(1+(5*r+96*r^2))^2*(1+(17*r+192*r^2))^3+
      64*(1+(r+48*r^2))*(1+(5*r+96*r^2))^2*(1+(17*r+192*r^2))^2+
      (1+(17*r+192*r^2))^6*(3712*r^2+81920*r^4+1245184*r^6+12582912*r^8+67108864*r^10)
        ≤ 98*(1-r-24*r^2)^4*(1-6*r^2)^2 := by interval_polynomial

private theorem spike_poly {r : ℝ} (h : Range r) :
    512*(1+2*r^2+11*r)^2 ≤ 515*((1-4*r^2)*(1-5*r^2))*(1-r^2) := by interval_polynomial

theorem D_bound {p : ℕ} (hp : 2^24≤p) : collisionPrice p ≤ 98*(p:ℝ)⁻¹ := by
  let r := (Real.sqrt p)⁻¹
  have d := primeRange hp
  have hD : 0<1-r-24*r^2 := by dsimp only [r]; linarith only [d.radius.small,d.sq_small]
  have h6 : 0<1-6*r^2 := by dsimp only [r]; linarith only [d.sq_small]
  unfold collisionPrice Dbal
  rw [d.square]
  apply (div_le_iff₀ (show 0<Lamc r (r^2) from mul_pos (pow_pos hD _) (pow_pos h6 _))).mpr
  unfold Sc Uc Pc Lamc
  rw [Ec_two,Ec_three,Ec_four]
  have H := mul_le_mul_of_nonneg_left (D_poly d.radius) (sq_nonneg r)
  dsimp only [r] at H
  linarith only [H]

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem spike_cost (hp : 2^24≤p) : spikePrice p / prob (fullLaw p) Avoid ≤ 515*(p:ℝ)⁻¹^2 := by
  let r := (Real.sqrt p)⁻¹
  have d := primeRange hp
  have hD : 0<1-r^2 := by dsimp only [r]; linarith only [d.sq_small]
  have h4 : 0<1-4*r^2 := by dsimp only [r]; linarith only [d.sq_small]
  have h5 : 0<1-5*r^2 := by dsimp only [r]; linarith only [d.sq_small]
  have hpq : (p:ℝ)=(r^2)⁻¹ := by dsimp only [r]; rw [←d.square,inv_inv]
  have he : etaL (ZMod p)=2*r^2+11*r := by simpa only [etaL,Protected.Features.eta,ZMod.card] using d.eta_formula
  have H := spike_poly d.radius
  change 512*(1+2*r^2+11*r)^2 ≤ 515*((1-4*r^2)*(1-5*r^2))*(1-r^2) at H
  have hy : 512*(1+2*r^2+11*r)^2 / (((1-4*r^2)*(1-5*r^2))*(1-r^2)) ≤ 515 :=
    (div_le_iff₀ (mul_pos (mul_pos h4 h5) hD)).mpr (by simpa only [mul_assoc] using H)
  have hr : 0<r := d.radius.pos
  have hm : prob (fullLaw p) Avoid = (1-4*r^2)*(1-5*r^2)/(1-r^2) := by
    rw [fullLaw,hP_eq,ZMod.card,hpq]; field_simp
  have hpair : 2/((p:ℝ)*(p-1))=2*r^4/(1-r^2) := by
    rw [hpq]; field_simp
  calc _ = r^4 * (512*(1+2*r^2+11*r)^2 / (((1-4*r^2)*(1-5*r^2))*(1-r^2))) := by
         unfold spikePrice rectangleMassUpper
         rw [he,d.square,hpair,hm]
         change 256*((1+(2*r^2+11*r))^2/(1-r^2))*(2*r^4/(1-r^2))/((1-4*r^2)*(1-5*r^2)/(1-r^2)) = _
         field_simp; ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left hy (by positivity : 0≤r^4)).trans_eq (by rw [hpq,inv_inv]; ring)

theorem squareError_le (hp : 2^24≤p) : squareError p≤1850/(p:ℝ) := by
  let r := (Real.sqrt p)⁻¹
  let q := (p:ℝ)⁻¹
  have d := primeRange hp
  have h1 : (2+r)^2-1≤3001/1000 := by
    have h := pow_le_pow_left₀ (show 0≤2+r by unfold r; positivity)
      (add_le_add (le_refl (2:ℝ)) d.radius.small) 2
    linarith only [h]
  have h0 : 0≤collisionPrice p := by
    unfold collisionPrice Dbal Sc Uc Pc Lamc
    rw [Ec_two,Ec_three,Ec_four]
    have hD : 0≤1-r-24*q := by dsimp only [r,q]; rw [d.square]; linarith only [d.radius.small,d.sq_small]
    have h6 : 0≤1-6*q := by dsimp only [q]; rw [d.square]; linarith only [d.sq_small]
    have P : 0≤96*q+3712*q^2+81920*q^3+1245184*q^4+12582912*q^5+67108864*q^6-96*q := by
      dsimp only [q]; ring_nf; positivity
    positivity
  have A := mul_le_mul h1 (D_bound hp) h0 (by norm_num : (0:ℝ)≤3001/1000)
  have B := mul_le_mul_of_nonneg_left (spike_cost hp) (Nat.cast_nonneg p)
  have ep : (p:ℝ)*(515*(p:ℝ)⁻¹^2)=515*q := by dsimp only [q]; field_simp
  rw [ep] at B
  have Q : 0≤q := by unfold q; positivity
  unfold squareError deletionPrice
  rw [one_div]
  change (1040:ℝ)/p+(((2+r)^2-1)*collisionPrice p+p*(spikePrice p/prob (fullLaw p) Avoid)) ≤ 1850/p
  rw [div_eq_mul_inv,div_eq_mul_inv]
  change 1040*q+_≤1850*q
  change _≤3001/1000*(98*q) at A
  rw [div_eq_mul_inv (spikePrice p)] at B
  linarith only [A,B,Q]

theorem raw_square_le (hp : 2^24≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (h6 : 6≤Fintype.card (ZMod p)) (f g : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) (fun x y => K0 x y * PositiveRoots.sqMean score x y - K0 x y) f g| ≤
      1850/(p:ℝ)*nrm (halfLaw h6) f*nrm (halfLaw h6) g :=
  (raw_square hp h3 w ao four h6 f g).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (squareError_le hp) (nrm_nonneg _ _)) (nrm_nonneg _ _))

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
