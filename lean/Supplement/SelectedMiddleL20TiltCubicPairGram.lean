module

public import Supplement.SelectedMiddleL20TiltCubicPairAnalysis
public import Sarkozy.PositiveRoots.Linear

/-! Real Gram formulas for the pair-score kernels and bounds for replacing the
rectangle-weighted core by the unweighted centered pair arms. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PositiveRoots
open Sarkozy.SpectralC (rp)
open Sarkozy.SpectralC.TwoLabel (fieldLaw)
open PairTransform (arm centeredArm kernel)
variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
private theorem kernel_mean (hp : p≠2) (b : PairT (ZMod p)) :
    (fieldLaw p).expect (kernel b)=-((p:ℝ)⁻¹) := by
  have h := sum_psiP_z (by rwa [ZMod.ringChar_zmod_n] : ringChar (ZMod p)≠2) b.property
  simp only [fieldLaw,FiniteLaw.expect_uniform,ZMod.card,kernel,h,neg_div,one_div]

private theorem mean_zero_arm (hp : p≠2) (s : Bool) (u : CoreT (ZMod p)→ℝ) (hu : ip coreLaw rmass u=0) :
    centeredArm s rmass u=arm s rmass u := by
  have mean : (fieldLaw p).expect (arm s rmass u)=0 := by
    unfold arm recAdj
    rw [Cuts.expect_comm]
    simp only [mul_assoc,FiniteLaw.expect_const_mul,FiniteLaw.expect_mul_const,kernel_mean hp]
    simp_rw [mul_left_comm (rmass _) (-(p:ℝ)⁻¹)]
    rw [FiniteLaw.expect_const_mul,show coreLaw.expect (fun x=>rmass x*u x)=0 from hu,mul_zero]
  funext t
  simp only [centeredArm,center,mean,sub_zero]

omit [Nonempty (CoreT (ZMod p))] in
theorem mean_zero_private_arm (hp : p≠2) (v : PairT (ZMod p)→ℝ) (hv : pairLaw.expect v=0) :
    center (fieldLaw p) (recAdj pairLaw kernel v)=recAdj pairLaw kernel v := by
  have mean : (fieldLaw p).expect (recAdj pairLaw kernel v)=0 := by
    unfold recAdj; rw [Cuts.expect_comm]
    simp only [FiniteLaw.expect_mul_const,kernel_mean hp,FiniteLaw.expect_const_mul,hv,mul_zero]
  funext t; simp only [center,mean,sub_zero]

theorem raw_core_gram (hp : p≠2) (s : Bool) (u : CoreT (ZMod p)→ℝ) (hu : ip coreLaw rmass u=0) :
    kernelForm coreLaw coreLaw (coreCross s) (fun c=>u c*rmass c) (fun c=>u c*rmass c)=
      (rp p)⁻¹*ip (fieldLaw p) (centeredArm s rmass u) (centeredArm (!s) rmass u) := by
  rw [mean_zero_arm hp s u hu,mean_zero_arm hp (!s) u hu]
  let K (s : Bool) t c := kernel (CoreFibre.corePair (p:=p) s c) t
  let v (c : CoreT (ZMod p)) := u c*rmass c
  have act (s) : arm s rmass u=recOp coreLaw (K s) v := by
    funext t
    unfold arm recAdj recOp K v
    exact coreLaw.expect_congr (fun c=>by ring)
  have gram : coreCross (p:=p) s=fun c d=>(rp p)⁻¹*gramKer (fieldLaw p) (K s) (K (!s)) c d := by
    funext c d
    unfold coreCross pairScoreK
    rw [PairTransform.score_ip]
    unfold rp; rw [inv_inv]; rfl
  rw [gram,kernelForm_smul,act,act,ip_recOp_recOp,kernelForm_apply]
  rfl

theorem raw_core_error (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno) (s : Bool) (u) :
    let r := rp p
    let K := fun d m => centeredArm (p:=p) d m u;
    -(10+25*r)*r^3*nrm coreLaw u^2 ≤
      ip (fieldLaw p) (K s rmass) (K (!s) rmass)-ip (fieldLaw p) (K s (fun _=>1)) (K (!s) (fun _=>1)) := by
  let r := rp p
  let U := nrm coreLaw u
  let π := fieldLaw p
  let B := fun d=>centeredArm d (fun _=>1) u
  let D := fun d=>centeredArm d (fun c=>rmass c-1) u
  have r0 : 0≤r := by dsimp [r,rp]; positivity
  have u0 : 0≤U := nrm_nonneg _ _
  have b (d) : nrm π (B d)≤r*U := by
    simpa only [nrm_one,mul_one] using PairTransform.centered_arm_bound (show 3≤p by omega) h3 d
      (fun _=>1) (fun _ _ _ _=>rfl) u
  have delta (d) : nrm π (D d)≤5*r^2*U := PairTransform.core_mass_arm_error hp h3 w ao d u
  have add (d) : centeredArm d rmass u=B d+D d := by
    have e : rmass (F:=ZMod p)=fun c=>1+(rmass c-1) := funext (fun c=>by ring)
    calc
      _ = centeredArm d (fun c=>1+(rmass c-1)) u := congrArg (fun m=>centeredArm d m u) e
      _ = _ := PairTransform.centered_arm_add d u _ _
  have bil (a c : ZMod p→ℝ) {x y : ℝ} (A : nrm π a≤x) (C : nrm π c≤y) :
      -(x*y)≤ ip π a c := (abs_le.mp ((abs_ip_le π a c).trans (mul_le_mul A C (nrm_nonneg _ _) ((nrm_nonneg _ _).trans A)))).1
  change -(10+25*r)*r^3*U^2≤ ip π (centeredArm s rmass u) (centeredArm (!s) rmass u) - ip π (B s) (B (!s))
  rw [add,add]
  have il (a b c : ZMod p→ℝ) : ip π (a+b) c=ip π a c+ip π b c := ip_add_left _ _ _ _
  have ir (a b c : ZMod p→ℝ) : ip π a (b+c)=ip π a b+ip π a c := by rw [ip_comm,il,ip_comm π b a,ip_comm π c a]
  rw [il,ir,ir]
  linarith only [bil _ _ (b s) (delta (!s)),bil _ _ (delta s) (b (!s)),bil _ _ (delta s) (delta (!s))]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
