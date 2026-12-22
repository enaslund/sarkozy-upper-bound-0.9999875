module

public import Supplement.SelectedMiddleL20TiltFibrePrice
public import Supplement.SelectedMiddleL20TiltUniformPrime

/-! Prime-dependent majorants for the averaged collision price. The constants
retain the first-order term in the normalized interval radius. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
open Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PositiveRoots
open CoherentFrame
open Protected.Features.Schur.Uniform
open Protected.PrivatePin (fullLaw)

def Small (r : ℝ) : Prop := 0<r ∧ r≤1/32768

theorem Small.substitute {r : ℝ} (h : Small r) : ∃ u : ℝ, 0≤u ∧ r=(32768+u)⁻¹ := by
  refine ⟨r⁻¹-32768,?_,?_⟩
  · have H : 32768*r≤1 := by linarith only [h.2]
    rw [sub_nonneg,le_inv_comm₀ (by norm_num) h.1]; linarith only [H]
  · rw [show 32768+(r⁻¹-32768)=r⁻¹ by ring,inv_inv]

macro "tilted_polynomial" : tactic => `(tactic|
  (obtain ⟨u,hu,he⟩ := Small.substitute ‹Small _›
   have hd : (0:ℝ)<32768+u := by positivity
   rw [he,←sub_nonneg]
   field_simp
   ring_nf
   positivity))

variable {r : ℝ}

theorem collision_poly (h : Small r) :
    32*(1+(5*r+96*r^2))^2*(1+(17*r+192*r^2))^3+
      64*(1+(r+48*r^2))*(1+(5*r+96*r^2))^2*(1+(17*r+192*r^2))^2+
      (1+(17*r+192*r^2))^6*(3712*r^2+81920*r^4+1245184*r^6+12582912*r^8+67108864*r^10)
        ≤ (96+5240*r)*(1-r-24*r^2)^4*(1-6*r^2)^2 := by tilted_polynomial

theorem core_poly (h : Small r) :
    32*(1+2*r^2+11*r)^4 ≤ (32+1410*r)*
      (((1-r^2)*(1-3*r^2)*(1-7*r^2))*((1-4*r^2)*(1-5*r^2))) := by tilted_polynomial

theorem private_poly (h : Small r) : 512*(1+2*r^2+11*r)^2 ≤
    (512+11270*r)*((1-4*r^2)*(1-5*r^2))*(1-r^2) := by tilted_polynomial

theorem small_of_prime {p : ℕ} (hp : 2^30≤p) : Small ((Real.sqrt p)⁻¹) := by
  have H : (32768:ℝ)≤Real.sqrt p := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num; exact hp)
  exact ⟨by positivity [H],by rw [one_div]; exact inv_anti₀ (by norm_num) H⟩

theorem balanced_cost {p : ℕ} (hp : 2^30≤p) : collisionPrice p ≤ (96+5240*(Real.sqrt p)⁻¹)*(p:ℝ)⁻¹ := by
  let r := (Real.sqrt p)⁻¹
  have d := primeRange (show 2^24≤p by omega)
  have hD : 0<1-r-24*r^2 := by dsimp only [r]; linarith only [d.radius.small,d.sq_small]
  have h6 : 0<1-6*r^2 := by dsimp only [r]; linarith only [d.sq_small]
  unfold collisionPrice Dbal
  rw [d.square]
  apply (div_le_iff₀ (show 0<Lamc r (r^2) from mul_pos (pow_pos hD _) (pow_pos h6 _))).mpr
  unfold Sc Uc Pc Lamc
  rw [Ec_two,Ec_three,Ec_four]
  have H := mul_le_mul_of_nonneg_left (collision_poly (small_of_prime hp)) (sq_nonneg r)
  dsimp only [r] at H
  linarith only [H]

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem fibre_cost (hp : 2^30≤p) : averagedFibre p/prob (fullLaw p) Avoid ≤
    (192+4700*(Real.sqrt p)⁻¹)*(p:ℝ)⁻¹^2 := by
  let r := (Real.sqrt p)⁻¹
  have d := primeRange (show 2^24≤p by omega)
  have qsq : (p:ℝ)⁻¹=r^2 := d.square
  have hq := d.sq_small
  change r^2≤1/4096^2 at hq
  have hD : 0<1-r^2 := by linarith only [hq]
  have h3 : 0<1-3*r^2 := by linarith only [hq]
  have h4 : 0<1-4*r^2 := by linarith only [hq]
  have h5 : 0<1-5*r^2 := by linarith only [hq]
  have h7 : 0<1-7*r^2 := by linarith only [hq]
  have hpq : (p:ℝ)=(r^2)⁻¹ := by dsimp only [r]; rw [←d.square,inv_inv]
  have he : etaL (ZMod p)=2*r^2+11*r := by simpa only [etaL,Protected.Features.eta,ZMod.card] using d.eta_formula
  have hr : 0<r := d.radius.pos
  have hm : prob (fullLaw p) Avoid = (1-4*r^2)*(1-5*r^2)/(1-r^2) := by
    rw [fullLaw,hP_eq,ZMod.card,hpq]; field_simp
  have hpair : 2/((p:ℝ)*(p-1))=2*r^4/(1-r^2) := by rw [hpq]; field_simp
  let V := (1-r^2)*(1-3*r^2)*(1-7*r^2)
  let P := (1-4*r^2)*(1-5*r^2)
  have hv : 0<V := mul_pos (mul_pos hD h3) h7
  have hP : 0<P := mul_pos h4 h5
  have hdens : coreCubeDensity p=16/V := by unfold coreCubeDensity V; simp only [div_eq_mul_inv,one_mul,qsq]
  have A : 32*(1+2*r^2+11*r)^4/(V*P) ≤ 32+1410*r := (div_le_iff₀ (mul_pos hv hP)).mpr (core_poly (small_of_prime hp))
  have B : 512*(1+2*r^2+11*r)^2/(P*(1-r^2))≤512+11270*r :=
    (div_le_iff₀ (mul_pos hP hD)).mpr (by simpa only [mul_assoc,P] using private_poly (small_of_prime hp))
  have eq : averagedFibre p/prob (fullLaw p) Avoid =
      (2*(32*(1+2*r^2+11*r)^4/(V*P))+512*(1+2*r^2+11*r)^2/(P*(1-r^2)))/3*r^4 := by
    unfold averagedFibre CoreFibre.price spikePrice rectangleMassUpper
    rw [he,qsq,hdens,hm,hpair]
    change (_/3)/(P/(1-r^2))=_
    field_simp; ring
  rw [eq,qsq]
  change _≤(192+4700*r)*(r^2)^2
  rw [show (r^2)^2=r^4 by ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [A,B,hr]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
