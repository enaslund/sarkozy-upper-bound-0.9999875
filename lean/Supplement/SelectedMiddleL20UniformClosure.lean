module

public import Supplement.SelectedMiddleL20UniformMass
public import Supplement.SelectedMiddleL20UniformScalarRows

/-! Combine the two operator prices with the guaranteed normalizer and the
published piece coefficient. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur.Uniform
open Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.PartV Sarkozy.Recentering
open PrivatePin (fullLaw)

theorem scalar_closure_at {p : ℕ} [Fact p.Prime] (g : ℝ)
    (hp : 2^24≤p) (h3 : p%4=3) (ao : Target.AhlgrenOno)
    [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] (h6 : 6≤Fintype.card (ZMod p))
    (r : ℝ) (hrp : (Real.sqrt p)⁻¹=r)
    (hg : (5477225576/1000000000:ℝ)+4*r+64000*r^2≤g)
    (hraw : price p (rectPrice p) ≤ 5*r^3+r*((5477225576/1000000000)+4*r+16500*r^2))
    (hpins : PrivatePin.privatePrice p+CorePin.corePrice p≤40100*r^3) :
    price p (rectPrice p) ≤ (((p:ℝ)-4)*(p-5)/((p:ℝ)*(p-1)))*
      (g*r*Z0 h6-18087936/((p:ℝ)*(p-1)))-PrivatePin.privatePrice p-CorePin.corePrice p := by
  let P := prob (fullLaw p) Avoid
  let M := (1-36*r^2)*(1-17*r^2)^2
  have d : PrimeRange p r := hrp ▸ primeRange hp
  have h1 := d.sq_small
  have hr := d.radius.pos
  have hm : 0≤1-17*r^2 := by linarith
  have h36 : 0≤1-36*r^2 := by linarith
  have hM : 0≤M := mul_nonneg h36 (sq_nonneg _)
  have hP : 0<P := hP_pos h6
  have hP1 : P≤1 := (fullLaw p).expect_le_const (fun x => by split <;> norm_num : ∀ x, (if Avoid x then (1:ℝ) else 0) ≤ 1)
  have B := Z0_rectangle_lower h3 h6
  rw [div_eq_mul_inv (36:ℝ),d.square] at B
  change _/P^2 ≤ Z0 h6 at B
  have B' := (div_le_iff₀ (sq_pos_of_pos hP)).mp (show _≤Z0 h6 from B)
  have hmZ : M≤Z0 h6*P^2 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm (d.mass h3 ao) 2) h36).trans B'
  have hZ : 0≤Z0 h6 := by
    by_contra! hn
    exact (not_lt_of_ge (hM.trans hmZ)) (mul_neg_of_neg_of_pos hn (sq_pos_of_pos hP))
  have hPZ : M≤P*Z0 h6 := by
    apply hmZ.trans
    rw [mul_comm P]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hP.le (sub_nonneg.mpr hP1)]) hZ
  have hgg : 0≤(5477225576/1000000000:ℝ)+4*r+64000*r^2 := by positivity
  have hnormal := normalization d.radius
  rw [mul_assoc (1-10*r^2) (1-36*r^2)] at hnormal
  change r*((5477225576/1000000000)+4*r+16500*r^2)+5*r^3+40100*r^3+4417*r^3≤(1-10*r^2)*M*r*((5477225576/1000000000:ℝ)+4*r+64000*r^2) at hnormal
  have hfinish : (1-10*r^2)*M*r*((5477225576/1000000000:ℝ)+4*r+64000*r^2)≤P*(g*r*Z0 h6) := by
    have h0 : (1-10*r^2)*M≤M := (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hM).trans_eq (one_mul _)
    have he := mul_le_mul (mul_le_mul_of_nonneg_right (h0.trans hPZ) hr.le) hg hgg
      (mul_nonneg (mul_nonneg hP.le hZ) hr.le)
    exact he.trans_eq (by ring)
  have H := hnormal.trans hfinish
  have hD : 0<1-r^2 := by linarith
  have hprice : 18087936/((p:ℝ)*(p-1)) ≤ 4417*r^3 := by
    have hpos : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
    have e : 18087936/((p:ℝ)*(p-1)) = 18087936*r^4/(1-r^2) := by
      rw [show r^4=(r^2)^2 by ring,←d.square]; field_simp
    rw [e,div_le_iff₀ hD]; exact double_pin d.radius
  have hpos : (0:ℝ)≤18087936/((p:ℝ)*(p-1)) := by
    have h : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    positivity
  have hD' := (mul_le_mul_of_nonneg_right hP1 hpos).trans ((one_mul _).le.trans hprice)
  change price p (rectPrice p) ≤ _*(_*r*Z0 h6-_)-_-_
  have ep : P=(((p:ℝ)-4)*(p-5)/((p:ℝ)*(p-1))) := by
    dsimp only [P,fullLaw]
    rw [hP_eq,ZMod.card]
  rw [←ep]
  linarith only [H,hD',hraw,hpins]

theorem scalar_closure {p : ℕ} [Fact p.Prime] (i : Fin 33) (hi : i.val < 26)
    (hp : pieceStart i≤p) (h3 : p%4=3) (ao : Target.AhlgrenOno)
    [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] (h6 : 6≤Fintype.card (ZMod p))
    (r : ℝ) (hrp : (Real.sqrt p)⁻¹=r)
    (hraw : price p (rectPrice p) ≤ 5*r^3+r*((5477225576/1000000000)+4*r+16500*r^2))
    (hpins : PrivatePin.privatePrice p+CorePin.corePrice p≤40100*r^3) :
    price p (rectPrice p) ≤ (((p:ℝ)-4)*(p-5)/((p:ℝ)*(p-1)))*
      (((params i .chamber).g:ℝ)*r*Z0 h6-18087936/((p:ℝ)*(p-1)))-PrivatePin.privatePrice p-CorePin.corePrice p := by
  have d : PrimeRange p r := hrp ▸ primeRange ((MiddlePrimeInputs.pieceStart_ge i).trans hp)
  have hg := row_gate i hi hp
  have hgamma : gamma=(5477225576/1000000000:ℝ) := by norm_num [gamma,gammaRat]
  rw [hgamma,d.square,d.root] at hg
  exact scalar_closure_at _ d.threshold h3 ao h6 r hrp hg hraw hpins

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur.Uniform
