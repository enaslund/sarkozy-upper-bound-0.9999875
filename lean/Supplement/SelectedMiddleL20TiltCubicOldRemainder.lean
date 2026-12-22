module

public import Supplement.SelectedMiddleL20TiltCubicPairVerified
public import Supplement.SelectedMiddleL20RectanglePrice290
public import Sarkozy.PositiveRoots.CoherentRectangleExpansion

/-! The actual eight-edge rectangle, its rank and its forty-two nonstar extraction
classes in the old cubic term. Replacing the full normalized rectangle by its two
centered star contributions costs at most 320/p, uniformly from 2³⁰ onwards. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
open Finset Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Labellings Sarkozy.PositiveRoots
open CoherentFrame (rectangleStar)
open Protected.Features Protected.Features.Schur
open Sarkozy.SpectralC (rp)
variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def oldStarForm (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) :=
  2*ip coreLaw u (recOp pairLaw rectangleStar v)

theorem old_star_remainder (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) (hv : pairLaw.expect v=0) :
    |oldModel u v-oldStarForm u v|≤320*(p:ℝ)⁻¹*(nrm coreLaw u^2+nrm pairLaw v^2) := by
  let r := rp p
  let U := nrm coreLaw u
  let V := nrm pairLaw v
  let κ (K : CoreT (ZMod p)→PairT (ZMod p)→ℝ) := ip coreLaw u (recOp pairLaw K v)
  have r0 : 0≤r := (small_of_prime hp).1.le
  have rmax : r≤1/32768 := (small_of_prime hp).2
  have hp24 : 2^24≤p := by omega
  have d := Uniform.primeRange hp24
  have qeq : (p:ℝ)⁻¹=r^2 := d.square
  have normV : 0≤V := nrm_nonneg _ _
  have normU : 0≤U := nrm_nonneg _ _
  have var := (mass_variation h3 (by omega) w ao).trans d.dA
  have mclose : |aNorm p-1|≤5*r := by
    have K := (Cuts.abs_expect_le_nrm coreLaw (fun c : CoreT (ZMod p)=>rmass c-1)).trans var
    have E := abs_ip_le (coreLaw (F:=ZMod p)) rmass (fun _=>1)
    rw [FiniteLaw.expect_sub,FiniteLaw.expect_const] at K
    simp only [ip,mul_one,nrm_one] at E
    change |coreLaw.expect rmass|≤aNorm p at E
    change |coreLaw.expect rmass-1|≤5*r at K
    have hA : aNorm p≤1+380*r^2 := d.a h3 w ao
    rw [abs_le]
    constructor
    · linarith only [(abs_le.mp K).1,(le_abs_self _).trans E]
    · linarith only [hA,mul_le_mul_of_nonneg_right rmax r0,r0]
  have rough : rectPrice p≤6*r := by
    have b : rectPrice p≤r*(Uniform.leading+11200*r^2) := d.rectangle h3 ao
    have s := pow_le_pow_left₀ r0 rmax 2
    have c : Uniform.leading+11200*r^2≤6 := by norm_num [Uniform.leading] at *; linarith only [s]
    linarith only [b,mul_le_mul_of_nonneg_left c r0]
  have cV : center pairLaw v=v := funext (fun b=>by simp [center,hv])
  have deflate : recOp pairLaw Rk v=recOp pairLaw Rc v := by
    funext c; rw [recOp_Rk_split,hv,mul_zero,add_zero,cV]
  have old : |κ Rk|≤6*r*U*V := by
    change |ip coreLaw u (recOp pairLaw Rk v)|≤_
    rw [deflate]
    have b := (rectangle_bound hp24 h3 w four v).trans (mul_le_mul_of_nonneg_right rough normV)
    have e := (abs_ip_le coreLaw u _).trans (mul_le_mul_of_nonneg_left b normU)
    linarith only [e]
  have split : κ Rk=κ rectangleStar+κ Nrect := by
    have e : recOp pairLaw Rk v = recOp pairLaw rectangleStar v+recOp pairLaw Nrect v := by
      funext c
      simp only [recOp,CoherentFrame.rectangle_before_centering (by omega : p≠2),add_mul,
        FiniteLaw.expect_add,FiniteLaw.expect_const_mul,hv,mul_zero,add_zero,Pi.add_apply]
    unfold κ; rw [e,ip_comm]
    have a (f g h : CoreT (ZMod p)→ℝ) : ip coreLaw (f+g) h=ip coreLaw f h+ip coreLaw g h := ip_add_left _ _ _ _
    rw [a,ip_comm coreLaw _ u,ip_comm coreLaw _ u]
  have err : |κ Nrect|≤290*r^2*U*V := by
    have h0 := rectangle_nonstar h3 hp24 w four v
    have h := h0.trans (mul_le_mul_of_nonneg_right (SmallRectangle.nonstar_290 hp24) normV)
    change nrm coreLaw (recOp pairLaw Nrect v)≤290*(p:ℝ)⁻¹*V at h
    rw [qeq] at h
    have b := (abs_ip_le coreLaw u _).trans (mul_le_mul_of_nonneg_left h normU)
    unfold κ
    linarith only [b]
  have eq : oldModel u v-oldStarForm u v=2*((aNorm p-1)*κ Rk+κ Nrect) := by
    change 2*aNorm p*κ Rk-2*κ rectangleStar=_
    linarith only [split]
  rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),qeq]
  have adjust := mul_le_mul mclose old (abs_nonneg _) (show 0≤5*r by positivity)
  rw [←abs_mul] at adjust
  have cost := (abs_add_le _ _).trans (add_le_add adjust err)
  change 2*|_|≤320*r^2*(U^2+V^2)
  linarith only [cost,mul_nonneg (sq_nonneg r) (sq_nonneg (U-V))]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
