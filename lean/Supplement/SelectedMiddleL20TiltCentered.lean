module

public import Supplement.SelectedMiddleL20TiltUniformPrime
public import Supplement.SelectedMiddleL20TiltRowData
public import Sarkozy.PositiveRoots.CoherentSoftGap

/-! The unweighted centered chamber compression throughout all six
individual-square intervals, retaining the actual injectivity losses. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Positive
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Protected.Features Protected.Features.Schur Protected.Features.Schur.Uniform
open Protected.PrivatePin (fullLaw)
variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem soft_centered (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (f g : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) (fun x y => Ksoft x y-1) f g| ≤
      (16*(Real.sqrt p)⁻¹)*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  let r := (Real.sqrt (p:ℝ))⁻¹
  have d := primeRange (show 2^24≤p by omega)
  have S : Small r := small_of_prime hp
  have cBound : rectPrice p ≤ (548/100)*r := by
    apply (d.rectangle h3 ao).trans
    unfold cCap leading
    rw [mul_comm (548/100:ℝ)]
    apply mul_le_mul_of_nonneg_left _ S.1.le
    linarith only [d.sq_small]
  have cap : rectPrice p ≤ 1+380*r^2 := cBound.trans (by nlinarith only [S.2,sq_nonneg r])
  have norm := rectangle_constant_gap (JointRows.PaleyGauss.chi_neg_one h3) (c:=rectPrice p)
    (s:=1+380*r^2) (d:=5*r) (Real.sqrt_nonneg _) (rectangle_bound (by omega) h3 w four)
    (d.a h3 w ao) cap ((mass_variation h3 (by omega) w ao).trans d.dA) g
  have h : (1+380*r^2)*rectPrice p+(1+380*r^2+1)*(5*r) ≤ 16*r := by
    apply (add_le_add_left (mul_le_mul_of_nonneg_left cBound (show 0 ≤ 1+380*r^2 by positivity)) _).trans
    tilted_polynomial
  rw [kernelForm_apply]
  change |ip (fullLaw p) f (recOp (fullLaw p) (fun x y => Ksoft x y-1) g)| ≤ _
  apply (abs_ip_le _ _ _).trans
  rw [fullLaw,CoherentFrame.Ksoft_sub_one_action]
  have H := norm.trans (mul_le_mul_of_nonneg_right h (nrm_nonneg _ _))
  exact (mul_le_mul_of_nonneg_left H (nrm_nonneg _ _)).trans_eq (by ring)

private theorem old_poly {r : ℝ} (h : Small r) :
    16*r+98*r^2*(1-9*r^2) ≤ 17*r*(1-9*r^2) := by tilted_polynomial

theorem old_centered (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (h6 : 6≤Fintype.card (ZMod p)) (f : Full p→ℝ) (hf : (halfLaw h6).expect f=0) :
    |kernelForm (halfLaw h6) (halfLaw h6) K0 f f| ≤ (17*(Real.sqrt p)⁻¹)*nrm (halfLaw h6) f^2 := by
  let r := (Real.sqrt (p:ℝ))⁻¹
  let μ := halfLaw (F:=ZMod p) h6
  let P := prob (fullLaw p) Avoid
  have S : Small r := small_of_prime hp
  have d := primeRange (show 2^24≤p by omega)
  have P0 : 0<1-9*r^2 := by linarith only [d.sq_small]
  have PP : 1-9*r^2 ≤ P := by simpa only [d.square] using avoid_floor hp (p:=p)
  have C := condLaw_abs (fullLaw p) Avoid (hP_pos h6) (fun x y => Ksoft x y-1) (c:=16*r)
    (fun v => by simpa only [←mul_assoc,←pow_two,mul_assoc] using soft_centered hp h3 w ao four v v) f
  have D := hD_balanced (weilBound_of_target w p (by omega)) (JointRows.PaleyGauss.chi_neg_one h3)
    (by rw [ZMod.card]; omega : 64≤Fintype.card (ZMod p)) f
  change |kernelForm μ μ _ f f| ≤ 16*r/P*nrm μ f^2 at C
  have E : |kernelForm μ μ collK f f| ≤ 98*r^2*nrm μ f^2 := by
    apply (show |kernelForm μ μ collK f f| ≤ collisionPrice p*nrm μ f^2 by
      simpa only [collisionPrice,ZMod.card] using D).trans
    exact mul_le_mul_of_nonneg_right (by simpa only [d.square] using D_bound (p:=p) (by omega)) (sq_nonneg _)
  have kernel : K0 (F:=ZMod p)=fun x y => ((Ksoft x y-1)+(1:ℝ))-collK x y := by funext x y; rw [K0_eq]; ring
  rw [kernel,kernelForm_sub_kernel,kernelForm_add_kernel,kernelForm_const]
  simp only [hf,mul_zero,add_zero]
  apply ((abs_sub _ _).trans (add_le_add C E)).trans
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply (add_le_add_left (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) S.1.le) P0 PP) _).trans
  change 16*r/(1-9*r^2)+98*r^2 ≤ 17*r
  rw [←le_sub_iff_add_le,div_le_iff₀ P0]
  nlinarith only [old_poly S]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Positive
