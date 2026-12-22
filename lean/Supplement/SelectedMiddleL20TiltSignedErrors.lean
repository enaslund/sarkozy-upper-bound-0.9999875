module

public import Supplement.SelectedMiddleL20TiltFibreScalars

/-! Collision losses for the linear row and the square error using the
separate measured core and private fibres in their actual multiplicities. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Protected.PrivatePin (fullLaw)
open Protected.Features.Schur.Uniform
variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem averaged_score_deletion (W : ℝ→ℝ) (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (h3 : p%4=3) (hp : 64≤p) (w : WeilBound (ZMod p)) (h6 : 6≤Fintype.card (ZMod p))
    (ho : ∀ j (x y : Full p), ¬spike j x y → |W (score j x y)| ≤ a)
    (he : ∀ j (x y : Full p), spike j x y → |W (score j x y)| ≤ b) (f g : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) (fun x y => (1/3:ℝ)*∑ j,collK x y*W (score j x y)) f g| ≤
      signedCollision p a b*nrm (halfLaw h6) f*nrm (halfLaw h6) g := by
  let s (j : Fin 3) := fibre p j/prob (fullLaw p) Avoid
  let C (j : Fin 3) := a*collisionPrice p+b*s j
  have hs (j : Fin 3) : s (Fin.rev j)=s j := by fin_cases j <;> rfl
  have B (j : Fin 3) := score_deletion_priced W a b ha hb h3 hp w h6 s hs
    (fun k x hx => conditioned_fibre k h3 (by omega) w h6 x hx) ho
    (fun k x y e => (he k x y e).trans (le_add_of_nonneg_left ha)) j f g
  apply (average_priced _ _ C f g B).trans_eq
  have e : (C 0+C 1+C 2)/3=signedCollision p a b := by
    change ((a*collisionPrice p+b*(CoreFibre.price p/prob (fullLaw p) Avoid))+
      (a*collisionPrice p+b*(spikePrice p/prob (fullLaw p) Avoid))+
      (a*collisionPrice p+b*(CoreFibre.price p/prob (fullLaw p) Avoid)))/3=_
    unfold signedCollision averagedFibre
    ring
  rw [e]

private theorem linear_poly {r : ℝ} (h : Small r) :
    (2+r)*(96+5240*r)+(192+4700*r)*r ≤ 193 := by tilted_polynomial

private theorem square_poly {r : ℝ} (h : Small r) :
    ((2+r)^2-1)*(96+5240*r)+(192+4700*r) ≤ 482 := by tilted_polynomial

theorem linear_deleted (hp : 2^30≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (h6 : 6≤Fintype.card (ZMod p))
    (f g : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) (fun x y => collK x y*etaBar score x y) f g| ≤
      (193*(p:ℝ)⁻¹)*nrm (halfLaw h6) f*nrm (halfLaw h6) g := by
  let r := (Real.sqrt (p:ℝ))⁻¹
  have d := primeRange (show 2^24≤p by omega)
  have S : Small r := small_of_prime hp
  have score' (j : Fin 3) (x y : Full p) (he : ¬spike j x y) : |id (score j x y)| ≤ 2+r := by
    simpa only [id_eq,r,one_div] using abs_score_ordinary j x y h3 w he
  have H := averaged_score_deletion id (2+r) (Real.sqrt p) (by positivity [S.1]) (Real.sqrt_nonneg _)
    h3 (by omega) w h6 score' abs_score_spike f g
  have e (x y : Full p) : collK x y*etaBar score x y=(1/3:ℝ)*∑ j,collK x y*id (score j x y) := by
    unfold etaBar; rw [←mul_sum]; dsimp only [id]; ring
  simp only [e]
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (nrm_nonneg _ _)
  apply mul_le_mul_of_nonneg_right _ (nrm_nonneg _ _)
  unfold signedCollision
  apply (add_le_add (mul_le_mul_of_nonneg_left (balanced_cost hp) (show 0 ≤ 2+r by positivity [S.1]))
    (mul_le_mul_of_nonneg_left (fibre_cost hp) (Real.sqrt_nonneg _))).trans
  have er : Real.sqrt (p:ℝ)=r⁻¹ := by unfold r; rw [inv_inv]
  rw [d.square,er]
  simp only [inv_inv]
  change (2+r)*((96+5240*r)*r^2)+r⁻¹*((192+4700*r)*(r^2)^2) ≤ 193*r^2
  have eq : (2+r)*((96+5240*r)*r^2)+r⁻¹*((192+4700*r)*(r^2)^2)=
      ((2+r)*(96+5240*r)+(192+4700*r)*r)*r^2 := by field_simp [S.1.ne']
  rw [eq]; exact mul_le_mul_of_nonneg_right (linear_poly S) (sq_nonneg _)

theorem square_deleted (hp : 2^30≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (h6 : 6≤Fintype.card (ZMod p))
    (f g : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) (fun x y => collK x y*(sqMean score x y-1)) f g| ≤
      (482*(p:ℝ)⁻¹)*nrm (halfLaw h6) f*nrm (halfLaw h6) g := by
  let r := (Real.sqrt (p:ℝ))⁻¹
  let a := (2+r)^2-1
  have d := primeRange (show 2^24≤p by omega)
  have S : Small r := small_of_prime hp
  have aa : 1 ≤ a := by unfold a; nlinarith only [S.1.le,sq_nonneg r]
  have W (j : Fin 3) (x y : Full p) (he : ¬spike j x y) : |score j x y^2-1| ≤ a := by
    have H := pow_le_pow_left₀ (abs_nonneg _) (abs_score_ordinary j x y h3 w he) 2
    rw [sq_abs,one_div] at H
    change _ ≤ (2+r)^2 at H
    exact abs_le.mpr ⟨by linarith only [aa,sq_nonneg (score j x y)],by dsimp only [a]; linarith only [H]⟩
  have E (j : Fin 3) (x y : Full p) (he : spike j x y) : |score j x y^2-1| ≤ (p:ℝ) := by
    have H := pow_le_pow_left₀ (abs_nonneg _) (abs_score_spike j x y he) 2
    rw [sq_abs,Real.sq_sqrt (Nat.cast_nonneg p)] at H
    have p1 : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
    exact abs_le.mpr ⟨by linarith only [p1,sq_nonneg (score j x y)],by linarith only [H]⟩
  have H := averaged_score_deletion (fun v => v^2-1) a p (zero_le_one.trans aa) (Nat.cast_nonneg _)
    h3 (by omega) w h6 W E f g
  have e (x y : Full p) : collK x y*(sqMean score x y-1)=(1/3:ℝ)*∑ j,collK x y*(score j x y^2-1) := by
    simp only [sqMean,Fin.sum_univ_three]; ring
  simp only [e]
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (nrm_nonneg _ _)
  apply mul_le_mul_of_nonneg_right _ (nrm_nonneg _ _)
  unfold signedCollision
  apply (add_le_add (mul_le_mul_of_nonneg_left (balanced_cost hp) (zero_le_one.trans aa))
    (mul_le_mul_of_nonneg_left (fibre_cost hp) (Nat.cast_nonneg _))).trans
  have eq : (p:ℝ)*((192+4700*r)*(p:ℝ)⁻¹^2)=(192+4700*r)*(p:ℝ)⁻¹ := by field_simp
  rw [eq]
  change a*((96+5240*r)*(p:ℝ)⁻¹)+(192+4700*r)*(p:ℝ)⁻¹ ≤ 482*(p:ℝ)⁻¹
  rw [←mul_assoc a,←add_mul]
  exact mul_le_mul_of_nonneg_right (square_poly S) (by positivity)

theorem square_error (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (h6 : 6≤Fintype.card (ZMod p)) (f g : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) (fun x y => K0 x y*sqMean score x y-K0 x y) f g| ≤
      (1522*(p:ℝ)⁻¹)*nrm (halfLaw h6) f*nrm (halfLaw h6) g := by
  let μ := halfLaw h6
  let A (x y : Full p) := Ksoft x y*sqMean score x y-Ksoft x y
  let B (x y : Full p) := collK x y*(sqMean score x y-1)
  have ek : (fun x y : Full p => K0 x y*sqMean score x y-K0 x y)=fun x y => A x y-B x y := by
    funext x y; rw [K0_eq]; unfold A B; ring
  have subform : kernelForm μ μ (fun x y => A x y-B x y) f g=kernelForm μ μ A f g-kernelForm μ μ B f g := by
    simp only [kernelForm,LinearMap.mk₂_apply,mul_sub,sub_mul,sum_sub_distrib]
  rw [ek,subform]
  have C := soft_square (by omega) h3 w ao four h6 f g
  have D := square_deleted hp h3 (weilBound_of_target w p (by omega)) h6 f g
  apply ((abs_sub _ _).trans (add_le_add C D)).trans_eq
  ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
