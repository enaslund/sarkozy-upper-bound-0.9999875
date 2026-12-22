module

public import Supplement.SelectedMiddleL20TiltCubicOldChart
public import Supplement.SelectedMiddleL20TiltCubicOldKernel
public import Supplement.SelectedMiddleL20TiltCubicOldBlock
public import Sarkozy.PositiveRoots.CoherentRectangleMeans

/-! The zeroth cubic matrix is exactly the signed rectangle star. The 320/p
physical remainder therefore proves the published 631/p old-error allowance.
Only the mixed and centered tests on the complementary subspace remain. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber

open Finset Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots
open Protected.PrivatePin (fullLaw)
open Protected.Features Protected.Features.Schur
open CoherentFrame (rectangleStar)
open Sarkozy.SpectralD StarMatrix
open Sarkozy.SpectralC (rp)
open ActiveFrame (independentTest density)
local notation "𝒮₆" => supports (Fin 6)

private theorem product_cross {X Y : Type*} [Fintype X] [Fintype Y] (α : FiniteLaw X) (β : FiniteLaw Y)
    (K : X→Y→ℝ) (u : X→ℝ) (v : Y→ℝ) (hu : α.expect u=0) (hv : β.expect v=0) :
    let F := fun x : X×Y=>u x.1+v x.2
    kernelForm (α.product β) (α.product β) (fun x y=>K x.1 y.2) F F=kernelForm α β K u v := by
  have inner (x : X) : (α.product β).expect (fun y=>K x y.2*(u y.1+v y.2))=β.expect (fun t=>K x t*v t) := by
    simp only [FiniteLaw.expect_product,mul_add,FiniteLaw.expect_add,FiniteLaw.expect_mul_const,
      FiniteLaw.expect_const_mul,hu,mul_zero,FiniteLaw.expect_const,zero_add]
  dsimp only
  simp only [kernelForm_apply,inner,FiniteLaw.expect_product,add_mul,FiniteLaw.expect_add,FiniteLaw.expect_const,
    FiniteLaw.expect_mul_const,hv,zero_mul,add_zero]

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

private theorem chart_form (hp : p≠2) (h3 : p%4=3) (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ)
    (hv : pairLaw.expect v=0) :
    let F := independentTest u v
    kernelForm (fullLaw p) (fullLaw p) (fun x y=>softStarPart D20 (labels x) (labels y)) F F=oldStarForm u v := by
  let μ := fullLaw p
  let F := independentTest u v
  let cross (x y : Full p) := rectangleStar x.1 y.2
  let shift (x _ : Full p) := oldRowShift x.1
  have k : (fun x y : Full p=>softStarPart D20 (labels x) (labels y))=
      fun x y=>cross x y+cross y x+shift x y+shift y x := funext (fun x=>funext (old_kernel_split hp h3 x))
  have flip (K : Full p→Full p→ℝ) : kernelForm μ μ (fun x y=>K y x) F F=kernelForm μ μ K F F :=
    kernelForm_transpose μ μ K F F
  have zero : kernelForm μ μ shift F F=0 := by
    rw [kernelForm_apply]; simp only [shift,FiniteLaw.expect_const_mul,show μ.expect F=0 from ActiveFrame.independent_mean u v hv,
      mul_zero,FiniteLaw.expect_const]
  have star := product_cross (coreLaw (F:=ZMod p)) (pairLaw (F:=ZMod p)) rectangleStar (center coreLaw u) v (expect_center _ _) hv
  have c : kernelForm μ μ cross F F=kernelForm coreLaw pairLaw rectangleStar (center coreLaw u) v := star
  have mean : coreLaw.expect (recOp pairLaw rectangleStar v)=0 := by
    unfold recOp
    rw [Cuts.expect_comm]; simp only [FiniteLaw.expect_mul_const,CoherentFrame.rectangleStar_column_mean,zero_mul,
      FiniteLaw.expect_const]
  have hcent : kernelForm coreLaw pairLaw rectangleStar (center coreLaw u) v=ip coreLaw u (recOp pairLaw rectangleStar v) := by
    rw [kernelForm_apply]
    change coreLaw.expect (fun x=>(u x-coreLaw.expect u)*recOp pairLaw rectangleStar v x)=_
    simp only [sub_mul,FiniteLaw.expect_sub,FiniteLaw.expect_const_mul,mean,mul_zero,sub_zero,ip]
  change kernelForm μ μ _ F F=_
  rw [k,PositiveRoots.Layer.kernelForm_add_kernel,PositiveRoots.Layer.kernelForm_add_kernel,
    PositiveRoots.Layer.kernelForm_add_kernel,flip cross,flip shift,zero,c,hcent]
  unfold oldStarForm; ring

theorem old_module_identity (hp : p≠2) (h3 : p%4=3) (h6 : 6≤Fintype.card (ZMod p))
    (hn : (injLabellings (ZMod p) G6).Nonempty) (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ)
    (hv : pairLaw.expect v=0) : ActiveFrame.moduleForm hn 0 u v=oldStarForm u v := by
  let μ := FiniteLaw.uniform (Fin 6→ZMod p)
  let F := independentTest u v
  let H := ActiveFrame.density (fullLaw p) labels F
  let Hc := fun x=>(H x:ℂ)
  let U := featAdj μ.weight 𝒮₆ Hc
  have avg : μ.expect H=0 := by
    have e := ActiveFrame.density_test (fullLaw p) labels F (fun _=>1)
    simpa only [mul_one,show (fullLaw p).expect F=0 from ActiveFrame.independent_mean u v hv] using e
  have cen : cent μ.weight Hc=Hc := by
    have hc : muE μ.weight Hc=0 := by rw [show muE μ.weight Hc=(μ.expect H:ℂ) from muE_ofReal μ H,avg,Complex.ofReal_zero]
    funext x; simp only [cent,hc,sub_zero]
  have inv : ∀ (s c : ZMod p) (x : Fin 6→ZMod p), s≠0 → IsSquare s→μ.weight (Sarkozy.SpectralC.affLab s c x)=μ.weight x :=
    fun _ _ _ _ _=>rfl
  have h := softStar_factor hp h3 μ.weight μ.total inv D20 Hc Hc
  rw [cen,ActiveFrame.old_block] at h
  have arms : (fun a=>U (ActiveFrame.index a))=ActiveFrame.joint hn u v :=
    funext (fun a=>funext (ActiveFrame.chart_coordinate h3 h6 hn u v hv a))
  change bil μ.weight Hc (softStarPart D20) Hc=(rp p:ℂ)*blockForm _ _ (fun a=>U (ActiveFrame.index a)) (fun a=>U (ActiveFrame.index a)) at h
  rw [arms,show bil μ.weight Hc (softStarPart D20) Hc=(kernelForm μ μ (softStarPart D20) H H:ℂ) from bil_ofReal μ _ H H] at h
  have e := congrArg Complex.re h
  simp only [Complex.ofReal_re,Complex.re_ofReal_mul] at e
  have X := (ActiveFrame.density_form (fullLaw p) labels F (softStarPart D20)).trans (chart_form hp h3 u v hv)
  exact e.symm.trans X

theorem old_lower_verified (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (hn : (injLabellings (ZMod p) G6).Nonempty) (u : CoreT (ZMod p)→ℝ)
    (v : PairT (ZMod p)→ℝ) (hv : pairLaw.expect v=0) :
    -631*(p:ℝ)⁻¹*(nrm coreLaw u^2+nrm pairLaw v^2) ≤ oldError hn u v := by
  unfold oldError
  rw [old_module_identity (by omega) h3 (by rw [ZMod.card]; omega) hn u v hv]
  have x := (abs_le.mp (old_star_remainder hp h3 w ao four u v hv)).1
  have n : 0≤(p:ℝ)⁻¹*(nrm coreLaw u^2+nrm pairLaw v^2) := by positivity
  linarith only [x,n]

/-- The only remaining chamber inequalities are the mixed and complementary quadratic
errors on the signed, unweighted score operator. -/
structure ComplementaryErrors (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] : Prop where
  mixed_lower : ∀ F : Full p→ℝ,
    -1715*(p:ℝ)⁻¹*nrm (fullLaw p) (H F)*nrm (fullLaw p) (P F) ≤
      kernelForm (fullLaw p) (fullLaw p) linearScore (H F) (P F)
  centered_lower : ∀ F : Full p→ℝ,
    -1715*(p:ℝ)⁻¹*nrm (fullLaw p) (H F)^2 ≤
      kernelForm (fullLaw p) (fullLaw p) centeredLinear (H F) (H F)

theorem ComplementaryErrors.toPrimeRemainders (h : ComplementaryErrors p) (hp : 2^30≤p) (h3 : p%4=3)
    (w : Target.Weil) (ao : Target.AhlgrenOno) (four : Target.FourCycle) : PrimeRemainders p :=
  ⟨fun hn u v _ hv=>old_lower_verified hp h3 w ao four hn u v hv,h.mixed_lower,h.centered_lower⟩

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
