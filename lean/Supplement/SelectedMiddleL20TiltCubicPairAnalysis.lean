module

public import Supplement.SelectedMiddleL20TiltCubicPairMarginal

/-! Weighted pair transforms on the two physical core projections. Moving a
square-affine-invariant mass through a projected pair costs its L² fluctuation. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairTransform

open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PositiveRoots
open Sarkozy.SpectralC (rp)
open Sarkozy.SpectralC.TwoLabel (fieldLaw)
variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def arm (s : Bool) (m u : CoreT (ZMod p)→ℝ) :=
  recAdj coreLaw (fun c t=>m c*kernel (CoreFibre.corePair s c) t) u

def Invariant (m : CoreT (ZMod p)→ℝ) := ∀ (α β : ZMod p) (ha : quadraticChar (ZMod p) α=1) c,
  m (affCoreEquiv ha β c)=m c

theorem arm_bound (hp : 3≤p) (h3 : p%4=3) (s : Bool) (m : CoreT (ZMod p)→ℝ) (hm : Invariant m) (u) :
    nrm (fieldLaw p) (arm s m u)≤(rp p*nrm coreLaw m)*nrm coreLaw u := by
  have r0 : 0≤rp p := by unfold rp; positivity
  let μ := coreLaw (F:=ZMod p)
  let π := fieldLaw p
  let K (c : CoreT (ZMod p)) t := m c*kernel (CoreFibre.corePair s c) t
  apply nrm_recAdj_le μ π K (mul_nonneg r0 (nrm_nonneg _ _)) _ u
  intro F
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg r0 (nrm_nonneg _ _)) (nrm_nonneg _ _))
  have sw (b : PairT (ZMod p)) : kernel (swapPair b)=kernel b := by
    funext z; unfold kernel psiP; exact mul_comm _ _
  have Kfun (c) : recOp π K F c=m c*ip π (kernel (CoreFibre.corePair s c)) F := by
    unfold recOp ip K; rw [←FiniteLaw.expect_const_mul]; apply π.expect_congr; intro z; ring
  rw [nrm_sq_expect]
  simp only [Kfun,mul_pow]
  rw [weighted_core_pair h3 s (fun c => m c^2) (fun α β ha c=>congrArg (·^2) (hm α β ha c))
    (fun a => (ip π (kernel a) F)^2) (fun a=>by rw [sw a]),←nrm_sq_expect]
  have B := kernel_map hp F
  change pairLaw.expect (fun a => (ip π (kernel a) F)^2)≤(p:ℝ)⁻¹*nrm π F^2 at B
  have re : rp p^2=(p:ℝ)⁻¹ := by unfold rp; rw [inv_pow,Real.sq_sqrt (by positivity)]
  rw [re]
  linarith only [mul_le_mul_of_nonneg_left B (sq_nonneg (nrm coreLaw m))]

noncomputable def centeredArm (s : Bool) (m u : CoreT (ZMod p)→ℝ) :=
  center (fieldLaw p) (arm s m u)

theorem centered_arm_bound (hp : 3≤p) (h3 : p%4=3) (s : Bool) (m : CoreT (ZMod p)→ℝ) (hm : Invariant m) (u) :
    nrm (fieldLaw p) (centeredArm s m u)≤(rp p*nrm coreLaw m)*nrm coreLaw u :=
  (nrm_center_le _ _).trans (arm_bound hp h3 s m hm u)

omit [Nonempty (PairT (ZMod p))] in
theorem centered_arm_add (s : Bool) (u m n : CoreT (ZMod p)→ℝ) :
    centeredArm s (fun c=>m c+n c) u=centeredArm s m u+centeredArm s n u := by
  have A : arm s (fun c => m c+n c) u = arm s m u+arm s n u := by
    funext z
    simp only [arm,recAdj,add_mul,FiniteLaw.expect_add,Pi.add_apply]
  funext z
  simp only [centeredArm,center,A,Pi.add_apply]
  change _ - (fieldLaw p).expect (fun i => arm s m u i+arm s n u i)=_
  rw [FiniteLaw.expect_add]; ring

theorem core_mass_arm_error (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno) (s : Bool) (u) :
    nrm (fieldLaw p) (centeredArm s (fun c=>rmass c-1) u) ≤ 5*rp p^2*nrm coreLaw u := by
  have d := Protected.Features.Schur.Uniform.primeRange (show 2^24≤p by omega)
  have n := (Protected.Features.mass_variation h3 (by omega) w ao).trans d.dA
  have A := centered_arm_bound (show 3≤p by omega) h3 s (fun c=>rmass c-1)
    (fun α β ha c=>by simp only [rmass_affine ha β c]) u
  have r0 : 0≤rp p := by unfold rp; positivity
  apply A.trans
  change nrm coreLaw (fun c : CoreT (ZMod p)=>rmass c-1)≤5*rp p at n
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left n r0) (nrm_nonneg coreLaw u)]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairTransform
