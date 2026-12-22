module

public import Supplement.SelectedMiddleL20TiltCubicCenteredVerified
public import Supplement.SelectedMiddleCoherentOneArm
public import Supplement.SelectedMiddleCoherentPhysicalLinear

/-! A single nonstar arm times a rectangle row mass and one pair score.
One free pair transform saves the square root in the normalization of the score. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.L20Cap Sarkozy.Labellings
open Protected.PrivatePin (fullLaw)
open Protected.Features Protected.Features.Schur PairTransform
open Sarkozy.PositiveRoots.CoherentFrame (rectangleRemainder)
open Sarkozy.SpectralC (rp)
open Sarkozy.SpectralC.TwoLabel (fieldLaw)
variable {p : ℕ} [Fact p.Prime]
variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
private theorem kernel_abs (a : PairT (ZMod p)) (z) : |kernel a z|≤1 := by
  unfold kernel psiP; rw [abs_mul]
  exact (mul_le_mul (abs_chi_le_one _) (abs_chi_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem nonstar_norm (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (four : Target.FourCycle)
    (v : PairT (ZMod p)→ℝ) : nrm coreLaw (recOp pairLaw rectangleRemainder v)≤(290*(p:ℝ)⁻¹)*nrm pairLaw v := by
  rw [CoherentFrame.rectangleRemainder_action]
  have bound := rectangle_nonstar h3 (show 2^24≤p by omega) w four (center pairLaw v)
  exact (bound.trans (mul_le_mul_of_nonneg_right (SmallRectangle.nonstar_290 (by omega)) (nrm_nonneg _ _))).trans
    (mul_le_mul_of_nonneg_left (nrm_center_le pairLaw v) (by positivity))

private theorem arm_price (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (four : Target.FourCycle)
    (U U' : CoreT (ZMod p)→ZMod p→ℝ) (V V' : PairT (ZMod p)→ZMod p→ℝ) (b c : ℝ)
    (hU : ∀ x z, |U x z|≤1) (hV : ∀ y z, |V' y z|≤1) (b0 : 0≤b) (c0 : 0≤c)
    (opU : ∀ v,nrm coreLaw (recOp (fieldLaw p) U' v)≤b*nrm (fieldLaw p) v)
    (opV : ∀ v,nrm pairLaw (recOp (fieldLaw p) V v)≤c*nrm (fieldLaw p) v)
    (price : b*c=rp p) (S : Full p→Full p→ℝ)
    (scoreEq : ∀ x y,S x y=Real.sqrt p*ip (fieldLaw p) (fun z=>U x.1 z*V x.2 z) (fun z=>U' y.1 z*V' y.2 z))
    (f g : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) (fun x y=>rectangleRemainder x.1 y.2*rmass y.1*S x y) f g|≤
      (291*(p:ℝ)⁻¹)*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  let ν := fullLaw p
  let K (x y : Full p) := rectangleRemainder x.1 y.2*
    ip (fieldLaw p) (fun z=>U x.1 z*V x.2 z) (fun z=>U' y.1 z*V' y.2 z)
  let G := fun y : Full p=>rmass y.1*g y
  have e : kernelForm ν ν (fun x y=>rectangleRemainder x.1 y.2*rmass y.1*S x y) f g=
      Real.sqrt p*kernelForm ν ν K f G := by
    simp only [kernelForm_apply,←ν.expect_const_mul]
    apply ν.expect_congr;intro x
    apply ν.expect_congr;intro y
    rw [scoreEq]; dsimp only [K,G]; ring
  have r0 := (small_of_prime hp).1.le
  have h0 : 0≤290*(p:ℝ)⁻¹ := by positivity
  have bound := Coherent.Expansion.arm_modulation coreLaw pairLaw (fieldLaw p) rectangleRemainder U U' V V' hU hV h0 b0 c0
    (nonstar_norm hp h3 w four) opU opV f G
  change |kernelForm ν ν K f G|≤_*nrm ν f*nrm ν G at bound
  have gn : nrm ν G≤(1+23*rp p)*nrm ν g :=
    nrm_mul_le ν (fun a : Full p=>rmass a.1) g (by positivity [r0]) (fun a=>rowMass_abs hp h3 (weilBound_of_target w p (by omega)) a.1)
  rw [e,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left bound (Real.sqrt_nonneg _)).trans
  have factor : Real.sqrt p*(290*(p:ℝ)⁻¹*b*c) = 290*(p:ℝ)⁻¹ := by
    rw [mul_assoc (290*_ : ℝ) b c,price,rp]
    field_simp
  have co : 290*(1+23*rp p)≤291 := by linarith only [(show rp p≤1/32768 from (small_of_prime hp).2)]
  calc _ = (Real.sqrt p*(290*(p:ℝ)⁻¹*b*c))*nrm ν f*nrm ν G := by ring
       _ ≤ (290*(p:ℝ)⁻¹)*nrm ν f*((1+23*rp p)*nrm ν g) := by rw [factor]; exact mul_le_mul_of_nonneg_left gn (mul_nonneg h0 (nrm_nonneg _ _))
       _ = (290*(1+23*rp p))*((p:ℝ)⁻¹*nrm ν f*nrm ν g) := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_right co (by positivity [nrm_nonneg ν f,nrm_nonneg ν g])).trans_eq (by ring)

private theorem constant_op {X Y : Type*} [Fintype X] [Fintype Y] (α : FiniteLaw X) (β : FiniteLaw Y) (F : Y→ℝ) :
    nrm α (recOp β (fun _ _=>1) F)≤1*nrm β F := by
  simp only [recOp,one_mul,nrm,ip,FiniteLaw.expect_const]
  rw [←sq,Real.sqrt_sq_eq_abs]
  exact Cuts.abs_expect_le_nrm β F

theorem nonstar_score_arm (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (four : Target.FourCycle)
    (j : Fin 3) (f g : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) (fun x y=>rectangleRemainder x.1 y.2*rmass y.1*score j x y) f g|≤
      (291*(p:ℝ)⁻¹)*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  have rr : 0≤rp p := (small_of_prime hp).1.le
  have sq : rp p^2=(p:ℝ)⁻¹ := by unfold rp; rw [inv_pow,Real.sq_sqrt (by positivity)]
  have core (side : Bool) : |kernelForm (fullLaw p) (fullLaw p)
      (fun x y=>rectangleRemainder x.1 y.2*rmass y.1*coreCross side x.1 y.1) f g|≤(291*(p:ℝ)⁻¹)*nrm (fullLaw p) f*nrm (fullLaw p) g := by
    apply arm_price hp h3 w four (fun c=>kernel (CoreFibre.corePair side c))
      (fun c=>kernel (CoreFibre.corePair (!side) c)) (fun _ _=>1) (fun _ _=>1) (rp p) 1
      (fun c z=>kernel_abs _ _) (fun _ _=>by norm_num) rr zero_le_one
    · intro v; apply nrm_le_of_sq_le _ _ rr
      rw [sq,nrm_sq_expect]
      exact core_map (by omega) h3 (!side) v
    · exact constant_op _ _
    · exact mul_one _
    · intro x y; simp only [mul_one]; exact score_ip _ _
  fin_cases j
  · exact core false
  · apply arm_price hp h3 w four (fun _ _=>1) (fun _ _=>1) kernel kernel 1 (rp p)
      (fun _ _=>by norm_num) kernel_abs zero_le_one rr (constant_op _ _)
    · intro v; apply nrm_le_of_sq_le _ _ rr; rw [sq,nrm_sq_expect]; exact kernel_map (by omega) v
    · exact one_mul _
    · intro x y; simp only [one_mul]; exact score_ip _ _
  · exact core true

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
