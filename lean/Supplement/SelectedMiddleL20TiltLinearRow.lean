module

public import Supplement.SelectedMiddleL20TiltCorePrediction
public import Supplement.SelectedMiddleL20TiltLinearSoft

/-! The linear-score row on independent chamber halves, in both core
orientations and the private orientation. All three refer to the same
accepting rectangle and the physical ordered-pair law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairTransform
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.SpectralC.TwoLabel
open Sarkozy.Labellings CoreFibre
open Protected.PrivatePin (fullLaw)

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem projected (h3 : p%4=3) (side : Bool) (f : PairT (ZMod p)→ℝ) :
    coreLaw.expect (fun C => f (corePair side C))=pairLaw.expect f := by
  have hm := JointRows.PaleyGauss.chi_neg_one h3
  cases side
  · exact core_marginal hm aPr (fun _ => aPr_affine) _ aPr_swap f
  · exact core_marginal hm cPr (fun _ => cPr_affine) _ cPr_swap f

theorem core_row (hp : 7<p) (h3 : p%4=3) (side : Bool) (x : Full p) :
    recOp (fullLaw p) (fun x y => Ksoft x y*pairScore (corePair side x.1).val (corePair (!side) y.1).val)
      (fun _ => 1) x=rmass x.1*predict (CoreFibre.density (!side) x.2) (corePair side x.1) := by
  let W (D : CoreT (ZMod p)) := pairScore (corePair side x.1).val (corePair (!side) D).val
  have e (D : CoreT (ZMod p)) (b : PairT (ZMod p)) : Ksoft x (D,b)*W D*1=Rk x.1 b*(Rk D x.2*W D) := by unfold Ksoft;ring
  change (fullLaw p).expect (fun y => Ksoft x y*W y.1*1)=_
  rw [fullLaw,FiniteLaw.expect_product]; simp only [e,FiniteLaw.expect_mul_const]
  change coreLaw.expect (fun D => rmass x.1*(Rk D x.2*W D))=_
  rw [FiniteLaw.expect_const_mul,predict]
  congr 1
  apply (pushforward hp h3 (!side) x.2 (fun a => pairScore (corePair side x.1).val a.val)).trans
  apply pairLaw.expect_congr; intro a; ring

theorem private_row (h3 : p%4=3) (x : Full p) :
    recOp (fullLaw p) (fun x y => Ksoft x y*pairScore x.2.val y.2.val) (fun _ => 1) x=
      coreLaw.expect (rmass (F:=ZMod p))*predict (Rk x.1) x.2 := by
  have e (D : CoreT (ZMod p)) (b : PairT (ZMod p)) :
      Ksoft x (D,b)*pairScore x.2.val b.val*1=(Rk D x.2*1)*(pairScore x.2.val b.val*Rk x.1 b) := by unfold Ksoft;ring
  unfold recOp fullLaw
  rw [FiniteLaw.expect_product]
  simp only [e,FiniteLaw.expect_const_mul,FiniteLaw.expect_mul_const,mul_one]
  have h := adj_one (JointRows.PaleyGauss.chi_neg_one h3) x.2
  simp only [recAdj,mul_one] at h
  rw [h]
  rfl

private theorem first_poly {r : ℝ} (h : Small r) : (1+2*r^2+11*r)^2 ≤ (1+23*r)*(1-r^2) := by tilted_polynomial

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem rectangle_upper (hp : 2^30≤p) : CoherentFrame.rectangleMassUpper p ≤ 1+23*(Real.sqrt p)⁻¹ := by
  let r := (Real.sqrt (p:ℝ))⁻¹
  have d := Protected.Features.Schur.Uniform.primeRange (show 2^24≤p by omega)
  have e : etaL (ZMod p)=2*r^2+11*r := by simpa only [etaL,Protected.Features.eta,ZMod.card] using d.eta_formula
  unfold CoherentFrame.rectangleMassUpper
  rw [e,d.square,div_le_iff₀ (show 0<1-r^2 by linarith only [d.sq_small])]
  simpa only [add_assoc,r] using first_poly (small_of_prime hp)

omit [Nonempty (CoreT (ZMod p))] in
theorem rowMass_abs (hp : 2^30≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (C : CoreT (ZMod p)) :
    |rmass C| ≤ 1+23*(Real.sqrt p)⁻¹ := by
  have hm := JointRows.PaleyGauss.chi_neg_one h3
  have p2 : ringChar (ZMod p)≠2 := by rw [ZMod.ringChar_zmod_n]; omega
  have n : 0 ≤ rmass C := pairLaw.expect_nonneg (fun b => mul_nonneg (Kz_nonneg hm C.property _) (Kz_nonneg hm C.property _))
  rw [abs_of_nonneg n]
  apply LE.le.trans _ (rectangle_upper hp)
  simpa only [CoherentFrame.rectangleMassUpper,ZMod.card] using rmass_le hm p2 w C

theorem core_row_norm (hp : 2^30≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (side : Bool) :
    nrm (fullLaw p) (recOp (fullLaw p) (fun x y => Ksoft x y*
      pairScore (corePair side x.1).val (corePair (!side) y.1).val) (fun _ => 1)) ≤
      (Real.sqrt p)⁻¹*(14142136/10000000+127*(Real.sqrt p)⁻¹) := by
  let r := (Real.sqrt (p:ℝ))⁻¹
  let a := 14142136/10000000+94*r
  have small : Small r := small_of_prime hp
  have ra : 0 ≤ r*a := by unfold a; positivity [small.1]
  have R0 : 0 ≤ 1+23*r := by positivity [small.1]
  have h (C : CoreT (ZMod p)) (b : PairT (ZMod p)) :
      (rmass C*predict (CoreFibre.density (!side) b) (corePair side C))^2 ≤
      (1+23*r)^2*(predict (CoreFibre.density (!side) b) (corePair side C))^2 := by
    rw [mul_pow]; apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (rowMass_abs hp h3 w C) 2
  have H (b : PairT (ZMod p)) : coreLaw.expect (fun C => (rmass C*predict (CoreFibre.density (!side) b) (corePair side C))^2) ≤
      (1+23*r)^2*(r*a)^2 := by
    apply (coreLaw.expect_mono (h · b)).trans
    rw [FiniteLaw.expect_const_mul,projected h3 side (fun a => predict (CoreFibre.density (!side) b) a^2),←nrm_sq_expect]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nrm_nonneg _ _) (core_prediction hp h3 w (!side) b) 2) (sq_nonneg _)
  rw [funext (core_row (by omega) h3 side)]
  have B : nrm (fullLaw p) (fun x : Full p => rmass x.1*predict (CoreFibre.density (!side) x.2) (corePair side x.1)) ≤
      (1+23*r)*(r*a) := by
    apply (abs_le_of_sq_le_sq' _ (mul_nonneg R0 ra)).2
    rw [nrm_sq_expect,fullLaw,FiniteLaw.expect_product,Cuts.expect_comm,mul_pow]
    exact pairLaw.expect_le_const H
  apply B.trans
  change (1+23*r)*(r*(14142136/10000000+94*r)) ≤ r*(14142136/10000000+127*r)
  tilted_polynomial

theorem private_row_norm (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno) :
    nrm (fullLaw p) (recOp (fullLaw p) (fun x y => Ksoft x y*pairScore x.2.val y.2.val) (fun _ => 1)) ≤
      (Real.sqrt p)⁻¹*(2+61*(Real.sqrt p)⁻¹) := by
  let r := (Real.sqrt (p:ℝ))⁻¹
  have small : Small r := small_of_prime hp
  have d := Protected.Features.Schur.Uniform.primeRange (show 2^24≤p by omega)
  have M := (Cuts.abs_expect_le_nrm coreLaw (rmass (F:=ZMod p))).trans (d.a h3 w ao)
  have e (C : CoreT (ZMod p)) : pairLaw.expect (fun b => predict (Rk C) b^2) ≤ (r*(2+60*r))^2 := by
    rw [←nrm_sq_expect]
    exact pow_le_pow_left₀ (nrm_nonneg _ _) (private_prediction hp h3 (weilBound_of_target w p (by omega)) C) 2
  rw [funext (private_row h3),nrm_smul]
  have B : nrm (fullLaw p) (fun x : Full p => predict (Rk x.1) x.2) ≤ r*(2+60*r) := by
    apply (abs_le_of_sq_le_sq' _ (by positivity [small.1])).2
    rw [nrm_sq_expect,fullLaw,FiniteLaw.expect_product]
    exact coreLaw.expect_le_const e
  apply (mul_le_mul M B (nrm_nonneg _ _) (by positivity)).trans
  change (1+380*r^2)*(r*(2+60*r)) ≤ r*(2+61*r)
  tilted_polynomial

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairTransform
