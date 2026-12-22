module

public import Supplement.SelectedMiddleL20TiltMass
public import Supplement.SelectedMiddleL20UniformRectangle
public import Sarkozy.PositiveRoots.SquareL20

/-! The physical softened part of the individual-tilt square error on the
conditioned chamber half. The estimate is bilinear. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted

open Finset Sarkozy.L20Cap Sarkozy.PartV Sarkozy.Cuts Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.Recentering
open Protected.Features.Schur Uniform
open Protected.PrivatePin (fullLaw)

private theorem square_polynomial {r : ℝ} (h : Range r) :
    4*(1+380*r^2)^2*(1-r^2)^2+256*(1+2*r^2+11*r)^2*(4+2*r^2*(1-r^2))
      ≤ 1040*((1-4*r^2)*(1-5*r^2))*(1-r^2) := by interval_polynomial

private theorem compress {X : Type*} [Fintype X] (μ : FiniteLaw X) (A : X → Prop) [DecidablePred A]
    (hP : 0<prob μ A) (K : X → X → ℝ) {c : ℝ}
    (h : ∀ f g, |kernelForm μ μ K f g|≤c*nrm μ f*nrm μ g) (f g : X→ℝ) :
    |kernelForm (condLaw μ A hP) (condLaw μ A hP) K f g|≤c/prob μ A*nrm (condLaw μ A hP) f*nrm (condLaw μ A hP) g := by
  let P := prob μ A
  let ν := condLaw μ A hP
  let lift (v : X→ℝ) := fun x => (if A x then (1:ℝ) else 0)*v x
  have hnorm (v : X→ℝ) : nrm μ (lift v) = Real.sqrt P * nrm ν v := by
    apply (sq_eq_sq₀ (nrm_nonneg _ _) (mul_nonneg (Real.sqrt_nonneg _) (nrm_nonneg _ _))).mp
    rw [mul_pow,Real.sq_sqrt hP.le]
    exact nrm_condLaw μ A hP v
  have he : kernelForm ν ν K f g = P⁻¹*P⁻¹*kernelForm μ μ K (lift f) (lift g) := by
    dsimp only [ν,lift,P]
    simp only [kernelForm, LinearMap.mk₂_apply,condLaw]
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
    field_simp
  rw [he, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hP) (inv_pos.mpr hP))]
  have B := h (lift f) (lift g)
  rw [hnorm,hnorm] at B
  apply (mul_le_mul_of_nonneg_left B (mul_nonneg (inv_nonneg.mpr hP.le) (inv_nonneg.mpr hP.le))).trans_eq
  change P⁻¹*P⁻¹*(c*(Real.sqrt P*nrm ν f)*(Real.sqrt P*nrm ν g))=c/P*nrm ν f*nrm ν g
  field_simp [show P≠0 from hP.ne']
  rw [Real.sq_sqrt hP.le]
  ring

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
private theorem score_squares (P Q : Full p) :
    sqMean score P Q = (1/3)*(pairScore (P.1.val 0,P.1.val 1) (Q.1.val 2,Q.1.val 3)^2+
      pairScore P.2.val Q.2.val^2+pairScore (P.1.val 2,P.1.val 3) (Q.1.val 0,Q.1.val 1)^2) := by
  rw [sqMean,Fin.sum_univ_three]; rfl

private theorem square_scalar {r : ℝ} (d : PrimeRange p r) :
    let q := 1/(p:ℝ)
    (4*q*(1+380*r^2)^2 + p*(256*((1+etaL (ZMod p))^2/(1-(p:ℝ)⁻¹))*((4/(1-q)+2*q)*q^2))) /
      prob (fullLaw p) Avoid ≤ 1040*q := by
  have hr := d.radius.pos
  have hD : 0<1-r^2 := by linarith only [d.sq_small]
  have h4 : 0<1-4*r^2 := by linarith only [d.sq_small]
  have h5 : 0<1-5*r^2 := by linarith only [d.sq_small]
  have hp : (p:ℝ)=(r^2)⁻¹ := by rw [←d.square,inv_inv]
  have hm : prob (fullLaw p) Avoid = (1-4*r^2)*(1-5*r^2)/(1-r^2) := by
    rw [fullLaw,hP_eq,ZMod.card,hp]; field_simp
  have he : etaL (ZMod p)=2*r^2+11*r := by simpa only [etaL,Protected.Features.eta,ZMod.card] using d.eta_formula
  dsimp only
  rw [one_div,d.square,he,hm,hp,div_le_iff₀ (div_pos (mul_pos h4 h5) hD)]
  have eq : 4*r^2*(1+380*r^2)^2+(r^2)⁻¹*(256*((1+(2*r^2+11*r))^2/(1-r^2))*((4/(1-r^2)+2*r^2)*(r^2)^2)) =
      r^2*(4*(1+380*r^2)^2*(1-r^2)^2+256*(1+2*r^2+11*r)^2*(4+2*r^2*(1-r^2)))/(1-r^2)^2 := by
    field_simp; ring
  rw [eq,div_le_iff₀ (sq_pos_of_pos hD)]
  apply (mul_le_mul_of_nonneg_left (square_polynomial d.radius) (sq_nonneg r)).trans_eq
  field_simp

theorem soft_square (hp : 2^24≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (h6 : 6≤Fintype.card (ZMod p)) (f g : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) (fun x y => Ksoft x y*sqMean score x y-Ksoft x y) f g| ≤
      1040/(p:ℝ)*nrm (halfLaw h6) f*nrm (halfLaw h6) g := by
  let r := (Real.sqrt p)⁻¹
  let s := 1+380*r^2
  let c := rectPrice p
  have d := primeRange hp
  have hc : 0≤c := Real.sqrt_nonneg _
  have hs : c ≤ s := by
    apply (d.rectangle h3 ao).trans
    unfold cCap leading
    have hh := mul_le_mul d.radius.small
      (show 5477225576/1000000000+11200*(Real.sqrt p)⁻¹^2≤6 by linarith only [d.sq_small])
      (by positivity) (by norm_num)
    dsimp only [s,r]
    nlinarith only [hh,sq_nonneg (Real.sqrt p)⁻¹]
  have B := soft_sq_price (JointRows.PaleyGauss.chi_neg_one h3) (by omega : p≠2)
    (weilBound_of_target w p (by omega)) four hc hs (rectangle_bound hp h3 w four) (d.a h3 w ao)
  have C := compress (fullLaw p) Avoid (hP_pos h6) _ B f g
  simp only [←score_squares,ZMod.card] at C
  apply C.trans
  have B' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (square_scalar d)
    (nrm_nonneg (halfLaw h6) f)) (nrm_nonneg (halfLaw h6) g)
  rw [show 1040/(p:ℝ)=1040*(1/p) by ring]
  exact B'

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
