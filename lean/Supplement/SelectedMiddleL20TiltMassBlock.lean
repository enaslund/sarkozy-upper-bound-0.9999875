module

public import Supplement.SelectedMiddleL20TiltMixedBlock

/-! Positive mass block and exact zero coupling to the protected complement.
Both identities are proved for the physical interpolating weight. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.WeightedRectangle
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.L20Cap Sarkozy.PositiveRoots
open Protected.Features
open Protected.PrivatePin (fullLaw)

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem core_head (h3 : p%4=3) (ha : aNorm p≠0) (W : ℝ→ℝ) (side : Bool) (f : CoreT (ZMod p)→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) (coreKernel W side) (coreLift f) (coreLift Schur.unitCore)=
      (aNorm p*PairMeans.mean p W)*ip coreLaw f rmass := by
  let K (C D : CoreT (ZMod p)) := W (pairScore (CoreFibre.corePair side C).val (CoreFibre.corePair (!side) D).val)
  have e (f : CoreT (ZMod p)→ℝ) : coreLift f=simple f (fun _ => 1) := by funext x; simp only [coreLift,simple,mul_one]
  rw [e,e]
  refine (core_factor coreLaw pairLaw Rk K f Schur.unitCore (fun _ => 1) (fun _ => 1)).trans ?_
  have ef (C D : CoreT (ZMod p)) :
      (f C*Schur.unitCore D*K C D)*(recOp pairLaw Rk (fun _ => 1) C*recOp pairLaw Rk (fun _ => 1) D)=
      (f C*rmass C/aNorm p)*(rmass D^2*K C D) := by rw [rec_one,rec_one,Schur.unitCore]; ring
  have h (C : CoreT (ZMod p)) : coreLaw.expect (fun D => rmass D^2*K C D)=aNorm p^2*PairMeans.mean p W :=
    PairMeans.core h3 W (!side) (CoreFibre.corePair side C)
  simp only [ef,FiniteLaw.expect_const_mul,h]
  unfold ip
  rw [←FiniteLaw.expect_const_mul]
  apply coreLaw.expect_congr; intro C
  field_simp

theorem private_head (h3 : p%4=3) (ha : aNorm p≠0) (W : ℝ→ℝ) (f : CoreT (ZMod p)→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) (privateKernel W) (coreLift f) (coreLift Schur.unitCore)=
      (aNorm p*PairMeans.mean p W)*ip coreLaw f rmass := by
  let K (b e : PairT (ZMod p)) := W (pairScore b.val e.val)
  have e (f : CoreT (ZMod p)→ℝ) : coreLift f=simple f (fun _ => 1) := by funext x; simp only [coreLift,simple,mul_one]
  rw [e,e]
  refine (private_factor coreLaw pairLaw Rk K f Schur.unitCore (fun _ => 1) (fun _ => 1)).trans ?_
  rw [Cuts.expect_comm]
  have ef (e b : PairT (ZMod p)) : (1*1*K b e)*(recAdj coreLaw Rk Schur.unitCore b*recAdj coreLaw Rk f e)=
      (aNorm p*recAdj coreLaw Rk f e)*K b e := by rw [adj_unit h3 ha]; ring
  simp only [ef,FiniteLaw.expect_const_mul,show ∀ e,pairLaw.expect (fun b => K b e)=PairMeans.mean p W from
    PairMeans.ordered_rev h3 W,FiniteLaw.expect_mul_const]
  have h := ip_recAdj coreLaw pairLaw Rk f (fun _ => 1)
  rw [show recOp pairLaw Rk (fun _ => 1) = rmass (F:=ZMod p) from funext rec_one] at h
  simp only [ip,mul_one] at h
  change aNorm p*pairLaw.expect (recAdj coreLaw Rk f)*PairMeans.mean p W=_
  rw [h]; unfold ip; ring

theorem head_score (h3 : p%4=3) (ha : aNorm p≠0) (W : ℝ→ℝ) (j : Fin 3) (f : CoreT (ZMod p)→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) (fun x y => Ksoft x y*W (score j x y)) (coreLift f) (coreLift Schur.unitCore)=
      (aNorm p*PairMeans.mean p W)*ip coreLaw f rmass := by
  fin_cases j
  · exact core_head h3 ha W false f
  · exact private_head h3 ha W f
  · exact core_head h3 ha W true f

noncomputable def interpolating (τ t : ℝ) (x y : Full p) := Ksoft x y*residualWeight τ t x y

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem symm (τ t : ℝ) (x y : Full p) : interpolating τ t x y=interpolating τ t y x := by
  simp only [interpolating,residualWeight,etaBar,sqMean,Fin.sum_univ_three,score_swap _ x y,Ksoft]
  rw [show Fin.rev (0:Fin 3)=2 from rfl, show Fin.rev (1:Fin 3)=1 from rfl, show Fin.rev (2:Fin 3)=0 from rfl]
  ring

theorem form_of_scores (τ t c : ℝ) (f g : Full p→ℝ)
    (h : ∀ j : Fin 3, kernelForm (fullLaw p) (fullLaw p)
      (fun x y => Ksoft x y*(τ+2*t*score j x y+t^2*score j x y^2)) f g=c) :
    kernelForm (fullLaw p) (fullLaw p) (interpolating τ t) f g=c := by
  let K (j : Fin 3) (x y : Full p) := Ksoft x y*(τ+2*t*score j x y+t^2*score j x y^2)
  have E : interpolating (p:=p) τ t=fun x y => (1/3:ℝ)*(K 0 x y+K 1 x y+K 2 x y) := by
    funext x y; simp only [interpolating,residualWeight,etaBar,sqMean,Fin.sum_univ_three,K]; ring
  rw [E,kernelForm_smul]
  simp only [Layer.kernelForm_add_kernel,K,h]
  ring

theorem head_root (h3 : p%4=3) (ha : aNorm p≠0) (τ t : ℝ) (f : CoreT (ZMod p)→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) (interpolating τ t) (coreLift f) (coreLift Schur.unitCore)=
      (aNorm p*PairMeans.coefficientAt p τ t)*ip coreLaw f rmass := by
  apply form_of_scores
  intro j
  have H := head_score h3 ha (fun z => τ+2*t*z+t^2*z^2) j f
  rw [PairMeans.polynomial (by omega)] at H; exact H

theorem mixed_root (h3 : p%4=3) (ha : aNorm p≠0) (τ t : ℝ) (f : CoreT (ZMod p)→ℝ) (g : PairT (ZMod p)→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) (interpolating τ t) (coreLift f) (pairLift g)=
      (aNorm p*PairMeans.coefficientAt p τ t)*ip coreLaw f (recOp pairLaw Rk g) := by
  apply form_of_scores
  intro j
  have H := mixed_score h3 ha (fun z => τ+2*t*z+t^2*z^2) j f g
  rw [PairMeans.polynomial (by omega)] at H; exact H

theorem head_diagonal (h3 : p%4=3) (ha : aNorm p≠0) (τ t : ℝ) (F : Full p→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) (interpolating τ t) (Schur.S F) (Schur.S F)=
      (PairMeans.coefficientAt p τ t*aNorm p^2)*nrm (fullLaw p) (Schur.S F)^2 := by
  have E : Schur.S F=Schur.t F • coreLift Schur.unitCore := rfl
  have u : ip coreLaw (Schur.unitCore (p:=p)) rmass=aNorm p := by
    rw [ip_comm]
    unfold ip Schur.unitCore
    have h := (nrm_sq_expect (coreLaw (F:=ZMod p)) rmass).symm
    change _=aNorm p^2 at h
    simp only [div_eq_mul_inv,←mul_assoc,←sq,FiniteLaw.expect_mul_const,h]
    field_simp
  rw [Schur.norm_S ha,E]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,head_root h3 ha,u]
  ring

theorem head_protected (h3 : p%4=3) (ha : aNorm p≠0) (τ t : ℝ) (F : Full p→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) (interpolating τ t) (Schur.S F) (Schur.P F)=0 := by
  let μ := fullLaw p
  let A := kernelForm μ μ (interpolating τ t)
  have Z : A (coreLift (Schur.u F)) (coreLift Schur.unitCore)=0 := by
    rw [head_root h3 ha,ip_comm,Schur.u_orthogonal ha,mul_zero]
  have Z' := kernelForm_symm_of μ (interpolating τ t) (symm _ _)
    (coreLift Schur.unitCore) (coreLift (Schur.u F))
  have T := mixed_root h3 ha τ t Schur.unitCore (Schur.v F)
  rw [←ip_recAdj] at T
  have adj : recAdj coreLaw Rk (Schur.unitCore (p:=p))=fun _ => aNorm p := funext (adj_unit h3 ha)
  rw [adj] at T
  simp only [ip,FiniteLaw.expect_const_mul,Schur.mean_v,mul_zero] at T
  change A (Schur.t F • coreLift Schur.unitCore) (coreLift (Schur.u F)+pairLift (Schur.v F))=0
  simp only [map_smul,LinearMap.smul_apply,map_add,smul_eq_mul]
  rw [show A (coreLift Schur.unitCore) (coreLift (Schur.u F))=0 from Z'.trans Z,
    show A (coreLift Schur.unitCore) (pairLift (Schur.v F))=0 from T]; ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.WeightedRectangle
