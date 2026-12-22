module

public import Supplement.SelectedMiddleL20CrossBlockNorm
public import Supplement.SelectedMiddleL20ProtectedMass
public import Supplement.SelectedMiddleL20ProtectedLifts

/-! The full protected compression of the constant pin kernels on the two physical subspaces. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
open Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering
open PrivatePin (Full fullLaw)

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def aZero (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] :=
  4*(p:ℝ)⁻¹+60*(p:ℝ)⁻¹^2*zSquared p

noncomputable def aOne (p : ℕ) := 2*(p:ℝ)⁻¹*(1+eta p)^2+16*(p:ℝ)⁻¹^2
noncomputable def constantPrice (p : ℕ) := 16*(p:ℝ)⁻¹*dA p^2+4*(p:ℝ)⁻¹*(eta p+dA p)^2

/-- Uniform upper price on P₋. The constant-label charge uses the direct d_A bound on the subspace orthogonal to a. -/
noncomputable def alpha (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] :=
  max (aZero p) (aOne p)+crossPrice p+constantPrice p

theorem protected_bound (h3 : p%4=3) (hp : 1024≤p) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (f : CoreT (ZMod p)→ℝ) (g : PairT (ZMod p)→ℝ) (hf : ip coreLaw rmass f=0) (hg : pairLaw.expect g=0) :
    kernelForm (fullLaw p) (fullLaw p) B (coreLift f+pairLift g) (coreLift f+pairLift g)≤
      alpha p*nrm (fullLaw p) (coreLift f+pairLift g)^2 := by
  let ν := fullLaw p
  let a := nrm coreLaw f
  let b := nrm pairLaw g
  let L := coreLift f
  let R := pairLift g
  let BM := kernelForm ν ν B
  have ha : 0≤a := nrm_nonneg _ _
  have hb : 0≤b := nrm_nonneg _ _
  have hA := (aMinus_pos hp).trans_le (aNorm_lower h3 hp w)
  have hdiag := lift_norm hA.ne' f g hg
  have LL : BM L L≤(aZero p+constantPrice p)*a^2 := by
    rw [show BM L L=kernelForm coreLaw coreLaw (fun C D => corePart (fun x => corePart (B x) D) C) f f from
      transport_block ν ν coreLaw coreLaw coreEval coreEval B L L f f (core_adjoint f) (core_adjoint f)]
    exact (core_block_bound h3 (by omega) w ao f hf).trans_eq (by unfold aZero constantPrice; dsimp only [a]; ring)
  have LR : BM L R≤crossPrice p*a*b := by
    rw [show BM L R=kernelForm coreLaw pairLaw (fun C d => corePart (fun x => privatePart (B x) d) C) f g from
      transport_block ν ν coreLaw pairLaw coreEval privateEval B L R f g (core_adjoint f) (private_adjoint g hg)]
    exact (le_abs_self _).trans (cross_block_bound h3 w f g)
  have RR : BM R R≤aOne p*b^2 := by
    rw [show BM R R=kernelForm pairLaw pairLaw (fun b d => privatePart (fun x => privatePart (B x) d) b) g g from
      transport_block ν ν pairLaw pairLaw privateEval privateEval B R R g g (private_adjoint g hg) (private_adjoint g hg)]
    rw [kernelForm_apply]
    apply (le_abs_self _).trans
    apply (abs_ip_le pairLaw g (recOp pairLaw (fun b d => privatePart (fun x => privatePart (B x) d) b) g)).trans
    exact (mul_le_mul_of_nonneg_left (private_block_norm h3 w g) hb).trans_eq (by dsimp only [aOne,b]; ring)
  have hX : 0≤crossPrice p := by unfold crossPrice eta SpectralC.rp; positivity
  have hD : 0≤constantPrice p := by unfold constantPrice; positivity
  have ha0 := mul_le_mul_of_nonneg_right (le_max_left (aZero p) (aOne p)) (sq_nonneg a)
  have ha1 := mul_le_mul_of_nonneg_right (le_max_right (aZero p) (aOne p)) (sq_nonneg b)
  have hx := mul_nonneg hX (sq_nonneg (a-b))
  have hd := mul_nonneg hD (sq_nonneg b)
  have sym : BM R L=BM L R := form_B_symm R L
  rw [hdiag]; change BM (L+R) (L+R)≤alpha p*(a^2+b^2)
  simp only [map_add,LinearMap.add_apply,sym]
  unfold alpha; nlinarith only [LL,LR,RR,ha0,ha1,hx,hd]

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
