module

public import Supplement.SelectedMiddleL20TiltCubicPairArms
public import Supplement.SelectedMiddleL20TiltCubicPairGram

/-! The pair-compression error from the four-error cubic gate holds on the actual
unweighted core/private law at every eligible prime. Only the old, mixed, and
centered errors remain as inputs to the six selected chamber rows. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.PartV
open Protected.PrivatePin (fullLaw)
open Protected.Features Protected.Features.Schur
open PairTransform (centeredArm)
open Sarkozy.SpectralC (rp)
open Sarkozy.SpectralC.TwoLabel (fieldLaw)
variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem pair_lower_verified (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (hn : (injLabellings (ZMod p) G6).Nonempty) (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ)
    (hu : ip coreLaw rmass u=0) (hv : pairLaw.expect v=0) :
    -9*(p:ℝ)⁻¹*(nrm coreLaw u^2+nrm pairLaw v^2) ≤ pairError hn u v := by
  let r := rp p
  let U := nrm coreLaw u
  let V := nrm pairLaw v
  let π := fieldLaw p
  let K := fun d m => centeredArm d m u
  let old (d) := ip π (K d (fun _=>1)) (K (!d) (fun _=>1))
  let new (d) := ip π (K d rmass) (K (!d) rmass)
  let P := kernelForm pairLaw pairLaw pairScoreK v v
  have rpos : 0<r := (small_of_prime hp).1
  have rmax : r≤1/32768 := (small_of_prime hp).2
  have qeq : r^2=(p:ℝ)⁻¹ := by dsimp [r,rp]; rw [inv_pow,Real.sq_sqrt (by positivity)]
  have cap (s) : -13*r^2*U^2≤r⁻¹*(new s-old s) := by
    have h := raw_core_error hp h3 w ao s u
    change -(10+25*r)*r^3*U^2 ≤ new s-old s at h
    have h13 : 10+25*r≤13 := by linarith only [rmax]
    apply le_of_mul_le_mul_left (a:=r) _ rpos
    rw [←mul_assoc r r⁻¹,mul_inv_cancel₀ rpos.ne',one_mul]
    linarith only [mul_le_mul_of_nonneg_right h13 (show 0≤r^3*U^2 by positivity),h]
  have weighted (s) : kernelForm coreLaw coreLaw (coreCross s) (fun c=>u c*rmass c) (fun c=>u c*rmass c)=r⁻¹*new s :=
    raw_core_gram (by omega) s u hu
  have h6 : 6≤Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  have module_eq := ActiveFrame.module_coordinates h3 h6 hn u v
  have raw_v : P=r⁻¹*ip π (ActiveFrame.privateArm v) (ActiveFrame.privateArm v) := by
    unfold ActiveFrame.privateArm
    rw [mean_zero_private_arm (by omega) v hv,←nrm_sq_eq]
    change kernelForm pairLaw pairLaw pairScoreK v v=(rp p)⁻¹*_
    rw [score_gram,rp,inv_inv]
  change ActiveFrame.moduleForm hn 1 u v-ActiveFrame.moduleForm hn 0 u v =
    r⁻¹*(old false+old true+ip π (ActiveFrame.privateArm v) (ActiveFrame.privateArm v))/3 at module_eq
  have balance : 3*pairError hn u v=
      r⁻¹*(new false-old false)+r⁻¹*(new true-old true)+(aNorm p^2-1)*P := by
    unfold pairError rawPairs
    dsimp only
    rw [weighted false,weighted true,module_eq]
    change 3*((r⁻¹*new false+r⁻¹*new true+aNorm p^2*P)/3-
      r⁻¹*(old false+old true+ip π (ActiveFrame.privateArm v) (ActiveFrame.privateArm v))/3)=_
    linarith only [raw_v]
  have P0 : 0≤P := by rw [raw_v,←nrm_sq_eq]; positivity
  have Pmax : P≤r*V^2 := by
    have h := (le_abs_self P).trans (pair_score_bound (show 3≤p by omega) v v)
    change P≤r*V*V at h
    linarith only [h]
  have floor : 1-5*r≤aNorm p := by
    have e := (abs_ip_le (coreLaw (F:=ZMod p)) rmass (fun _ => 1))
    simp only [ip,mul_one,nrm_one] at e
    have k := (Cuts.abs_expect_le_nrm coreLaw (fun c : CoreT (ZMod p) => rmass c-1)).trans
      ((mass_variation h3 (by omega) w ao).trans ((Uniform.primeRange (show 2^24≤p by omega)).dA))
    rw [FiniteLaw.expect_sub,FiniteLaw.expect_const] at k
    change |coreLaw.expect rmass|≤aNorm p at e
    change |coreLaw.expect rmass-1|≤5*r at k
    linarith only [(abs_le.mp k).1,(le_abs_self _).trans e]
  have pcap : -10*r^2*V^2≤(aNorm p^2-1)*P := by
    have a : -10*r≤aNorm p^2-1 := by nlinarith only [floor,sq_nonneg (aNorm p-1)]
    linarith only [mul_le_mul_of_nonneg_right a P0,
      mul_le_mul_of_nonneg_left Pmax (show 0≤10*r by positivity)]
  rw [←qeq]
  change -9*r^2*(U^2+V^2)≤pairError hn u v
  linarith only [balance,pcap,cap true,cap false,mul_nonneg (sq_nonneg r) (sq_nonneg U),
    mul_nonneg (sq_nonneg r) (sq_nonneg V)]

/-- The three outstanding analytical comparisons in the unweighted prime chamber.
Each is shared by all six selected tilts. -/
structure PrimeRemainders (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] : Prop where
  old_lower : ∀ (hn : (injLabellings (ZMod p) G6).Nonempty) u v,
    ip coreLaw rmass u=0 → pairLaw.expect v=0 →
    -631*(p:ℝ)⁻¹*(nrm coreLaw u^2+nrm pairLaw v^2) ≤ oldError hn u v
  mixed_lower : ∀ F : Full p→ℝ,
    -1715*(p:ℝ)⁻¹*nrm (fullLaw p) (H F)*nrm (fullLaw p) (P F) ≤
      kernelForm (fullLaw p) (fullLaw p) linearScore (H F) (P F)
  centered_lower : ∀ F : Full p→ℝ,
    -1715*(p:ℝ)⁻¹*nrm (fullLaw p) (H F)^2 ≤
      kernelForm (fullLaw p) (fullLaw p) centeredLinear (H F) (H F)

theorem PrimeRemainders.toPrimeErrors (h : PrimeRemainders p) (hp : 2^30≤p) (h3 : p%4=3)
    (w : Target.Weil) (ao : Target.AhlgrenOno) : PrimeErrors p :=
  ⟨h.old_lower,pair_lower_verified hp h3 w ao,h.mixed_lower,h.centered_lower⟩

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
