module

public import Supplement.SelectedMiddleL20TiltCubicStarFactor
public import Supplement.SelectedMiddleL20TiltCubicProductMaps

/-! The three selected pair-score placements on one rectangle star and one physical
row mass. The core placements have a scalar diagonal exception. The private placement
tests that exception against a function orthogonal to the row mass. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.L20Cap Sarkozy.Labellings
open Protected.PrivatePin (fullLaw)
open Protected.Features Protected.Features.Schur
open Sarkozy.SpectralC.TwoLabel (fieldLaw)
open Sarkozy.PositiveRoots.CoherentFrame (rectangleStar coreWKernel pairVKernel pairEKernel coreZKernel pairV_norm pairE_norm coreW_norm)
open Coherent Coherent.Expansion

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

private theorem mark_core_op (hp : 2^30≤p) (h3 : p%4=3) (s) (v : ZMod p→ℝ) :
    nrm coreLaw (recOp (fieldLaw p) (coreMark s) v)≤rad p*nrm (fieldLaw p) v := by
  apply nrm_le_of_sq_le _ _ (rad_pos (p:=p)).le
  rw [←rad_sq,nrm_sq_expect]
  simp only [funext (core_mark_eq (p:=p) s)]
  exact PairTransform.core_map (by omega) h3 s v

omit [Nonempty (CoreT (ZMod p))] in
theorem mark_pair_op (hp : 2^30≤p) (v : ZMod p→ℝ) :
    nrm pairLaw (recOp (fieldLaw p) privateMark v)≤rad p*nrm (fieldLaw p) v := by
  apply nrm_le_of_sq_le _ _ (rad_pos (p:=p)).le
  rw [←rad_sq,nrm_sq_expect]
  simp only [funext (private_mark_eq (p:=p))]
  exact PairTransform.kernel_map (by omega) v

noncomputable def massTimes (g : Full p→ℝ) (y : Full p) := rmass y.1*g y

theorem mass_test_norm (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (g : Full p→ℝ) :
    nrm (fullLaw p) (massTimes g)≤(1+23*rad p)*nrm (fullLaw p) g :=
  nrm_mul_le (fullLaw p) (fun x : Full p=>rmass x.1) g (by positivity [rad_pos (p:=p)])
    (fun x=>PairTransform.rowMass_abs hp h3 (weilBound_of_target w p (by omega)) x.1)

section Budget
theorem sum_price {r a b A B F G M : ℝ} (h : r≤1/32768) (f0 : 0≤F) (g0 : 0≤G) (m0 : 0≤M)
    (mass : M≤(1+23*r)*G) (a0 : |A|≤a*F*M) (b0 : |B|≤b*F*M) (ac : a≤30*r^2) (bc : b≤30*r^2) :
    |Real.sqrt 30*A+2*B|≤250*r^2*F*G := by
  have A' := a0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ac f0) m0)
  have B' := b0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bc f0) m0)
  have sr : Real.sqrt 30≤6 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  apply (add_le_add (mul_le_mul sr A' (abs_nonneg _) (by norm_num)) (mul_le_mul_of_nonneg_left B' (by norm_num : (0:ℝ)≤2))).trans
  have n := mul_nonneg (mul_nonneg (sq_nonneg r) f0) g0
  calc _ = (240*r^2*F)*M := by ring
       _ ≤ (240*r^2*F)*((1+23*r)*G) := mul_le_mul_of_nonneg_left mass (by positivity)
       _ = (240*(1+23*r))*(r^2*F*G) := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_right (show 240*(1+23*r)≤250 by linarith only [h]) n).trans_eq (by ring)
end Budget

theorem weighted_sum {X : Type*} [Fintype X] (μ : FiniteLaw X) (K A B : X→X→ℝ) (m : X→ℝ)
    (eq : ∀ x y,K x y=(Real.sqrt 30*A x y+2*B x y)*m y) (f g : X→ℝ) :
    kernelForm μ μ K f g=Real.sqrt 30*kernelForm μ μ A f (fun y=>m y*g y)+2*kernelForm μ μ B f (fun y=>m y*g y) := by
  have e : kernelForm μ μ K f g=kernelForm μ μ (fun x y=>Real.sqrt 30*A x y+2*B x y) f (fun y=>m y*g y) := by
    simp only [kernelForm_apply]
    apply μ.expect_congr;intro x
    congr 1
    apply μ.expect_congr; intro y; rw [eq];ring
  rw [e,Layer.kernelForm_add_kernel,kernelForm_smul,kernelForm_smul]

theorem mixed_core_star (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (side) (f g : Full p→ℝ) (hf : massMean f=0) :
    |kernelForm (fullLaw p) (fullLaw p) (fun x y=>rectangleStar x.1 y.2*rmass y.1*coreCross side x.1 y.1) f g|≤
      (250*(p:ℝ)⁻¹)*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  let π := fieldLaw p
  let ν := fullLaw p
  let r := rad p
  let T := markedCore side
  let A := armKernel π π (coreMark side) zCore (coreMark (!side)) pairVKernel
  let B := armKernel π π (coreMark side) coreWKernel (coreMark (!side)) pairEKernel
  have r0 := (rad_pos (p:=p)).le
  have small : r≤1/32768 := ProductRange.r_upper hp
  have hT : 2≤T.card := by cases side <;> decide
  have hw := weilBound_of_target w p (by omega : p≠2)
  have za (v : ZMod p×ZMod p→ℝ) : |zCoefficient p T*literalMean v|≤(26/100)*nrm (π.product π) v := by
    rw [abs_mul];exact mul_le_mul (ProductRange.zCoefficient_abs hp T) (literalMean_abs v) (abs_nonneg _) (by norm_num)
  have a := armKernel_bound coreLaw pairLaw π π (coreMark side) zCore (coreMark (!side)) pairVKernel
    (fun v=>zCoefficient p T*literalMean v) (show 0≤25*r by positivity) r0 zero_le_one (by norm_num : (0:ℝ)≤26/100)
    (show 0≤5*r by positivity) (ProductRange.rawZ_residual hp h3 hw four T hT) za (mark_core_op hp h3 (!side))
    (fun v=>by rw [one_mul];exact pairV_norm v) f (massTimes g) (weighted_test_mean hp h3 w ao f hf)
  have b := armKernel_bound coreLaw pairLaw π π (coreMark side) coreWKernel (coreMark (!side)) pairEKernel
    (fun _=>0) (show 0≤9*r by positivity) r0 zero_le_one (by norm_num : (0:ℝ)≤0) (show 0≤5*r by positivity)
    (fun v=>by simp only [sub_zero];exact ProductRange.rawW_bound hp h3 T hT v) (fun _=>by simp)
    (mark_core_op hp h3 (!side)) (fun v=>by rw [one_mul]; exact pairE_norm (by omega) v)
    f (massTimes g) (weighted_test_mean hp h3 w ao f hf)
  have eq (x y : Full p) : rectangleStar x.1 y.2*rmass y.1*coreCross side x.1 y.1=
      (Real.sqrt 30*A x y+2*B x y)*rmass y.1 := by
    dsimp only [A,B]
    rw [armKernel_product,armKernel_product]
    simp only [coreCross,pairScoreK,PairTransform.score_ip,core_mark_eq]
    unfold rectangleStar
    change ((r*Real.sqrt 30)*ip π (zCore x.1) (pairVKernel y.2)+(2*r)*ip π (coreWKernel x.1) (pairEKernel y.2))*_*_ = _
    linear_combination ((Real.sqrt 30*ip π (zCore x.1) (pairVKernel y.2)+2*ip π (coreWKernel x.1) (pairEKernel y.2))*
      (rmass y.1*ip π (PairTransform.kernel (CoreFibre.corePair side x.1)) (PairTransform.kernel (CoreFibre.corePair (!side) y.1)))) *
      rad_sqrt (p:=p)
  rw [weighted_sum ν _ A B (fun y=>rmass y.1) eq]
  rw [rad_sq]
  exact sum_price small (nrm_nonneg _ _) (nrm_nonneg _ _) (nrm_nonneg _ _) (mass_test_norm hp h3 w g) a b
    (by change (25*r+5*r*(26/100))*r*1≤30*r^2;nlinarith only [sq_nonneg r])
    (by change (9*r+5*r*0)*r*1≤30*r^2;nlinarith only [sq_nonneg r])

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
