module

public import Supplement.SelectedMiddleL20TiltCubicMixedExpansion
public import Supplement.SelectedMiddleCoherentRankFactor
public import Supplement.SelectedMiddleCoherentRawE

/-! Product arms on tests orthogonal to the row mass. The exceptional diagonal
has scalar output, so an approximately mean-zero test pays only its mean. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.L20Cap Sarkozy.Labellings
open Protected.PrivatePin (fullLaw)
open Protected.Features Protected.Features.Schur
open Sarkozy.SpectralC.TwoLabel (fieldLaw)
open Coherent Coherent.Expansion

section Abstract
variable {X Y Z T : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]

noncomputable def armKernel (π : FiniteLaw Z) (κ : FiniteLaw T)
    (A : X→Z→ℝ) (B : X→T→ℝ) (U : X→Z→ℝ) (V : Y→T→ℝ) (x y : X×Y) :=
  ip (π.product κ) (fun q=>A x.1 q.1*B x.1 q.2) (fun q=>U y.1 q.1*V y.2 q.2)

omit [Fintype X] [Fintype Y] in
theorem armKernel_product (π : FiniteLaw Z) (κ : FiniteLaw T)
    (A : X→Z→ℝ) (B : X→T→ℝ) (U : X→Z→ℝ) (V : Y→T→ℝ) (x y : X×Y) :
    armKernel π κ A B U V x y=ip π (A x.1) (U y.1)*ip κ (B x.1) (V y.2) := by
  simp only [armKernel,ip,FiniteLaw.expect_product,←FiniteLaw.expect_mul_const]
  apply π.expect_congr;intro z
  rw [←κ.expect_const_mul]
  apply κ.expect_congr;intro t;ring

theorem armKernel_bound (α : FiniteLaw X) (β : FiniteLaw Y) (π : FiniteLaw Z) (κ : FiniteLaw T)
    (A : X→Z→ℝ) (B : X→T→ℝ) (U : X→Z→ℝ) (V : Y→T→ℝ) (e : (Z×T→ℝ)→ℝ)
    {c a b d δ : ℝ} (hc : 0≤c) (ha : 0≤a) (hb : 0≤b) (hd : 0≤d) (hδ : 0≤δ)
    (res : ∀ F, nrm α (fun x=>recOp (π.product κ) (fun x q=>A x q.1*B x q.2) F x-e F)≤c*nrm (π.product κ) F)
    (exc : ∀ F, |e F|≤d*nrm (π.product κ) F)
    (hU : ∀ F,nrm α (recOp π U F)≤a*nrm π F) (hV : ∀ F,nrm β (recOp κ V F)≤b*nrm κ F)
    (f g : X×Y→ℝ) (mean : |(α.product β).expect f|≤δ*nrm (α.product β) f) :
    |kernelForm (α.product β) (α.product β) (armKernel π κ A B U V) f g|≤
      ((c+δ*d)*a*b)*nrm (α.product β) f*nrm (α.product β) g := by
  let ν := α.product β
  let γ := π.product κ
  let R := fun (x : X) (q : Z×T)=>A x q.1*B x q.2
  let G := recAdj ν (fun (y : X×Y) (q : Z×T)=>U y.1 q.1*V y.2 q.2) g
  let m := meanRight β f
  have gn : nrm γ G≤(a*b)*nrm ν g := nrm_recAdj_le ν γ _ (mul_nonneg ha hb)
    (tensor_norm α β π κ U V ha hb hU hV) g
  have mn : nrm α m≤nrm ν f := by
    apply le_of_sq_le_sq _ (nrm_nonneg _ _);rw [nrm_sq_expect,nrm_sq_expect,FiniteLaw.expect_product]
    exact α.expect_mono (fun _=>β.mean_sq_le_second_moment _)
  have me : α.expect m=ν.expect f := (FiniteLaw.expect_product ..).symm
  unfold armKernel
  rw [marginal_synth α β γ R (fun (y : X×Y) (q : Z×T)=>U y.1 q.1*V y.2 q.2) f g]
  change |ip α m (recOp γ R G)|≤_
  have eq : ip α m (recOp γ R G)=ip α m (fun x=>recOp γ R G x-e G)+(ν.expect f)*(e G) := by
    simp only [ip,mul_sub,FiniteLaw.expect_sub,FiniteLaw.expect_mul_const,me];ring
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have h1 := (abs_ip_le α m (fun x=>recOp γ R G x-e G)).trans (mul_le_mul mn (res G) (nrm_nonneg _ _) (nrm_nonneg _ _))
  have h2 := mul_le_mul mean (exc G) (abs_nonneg _) (mul_nonneg hδ (nrm_nonneg ν f))
  apply (add_le_add h1 h2).trans
  calc _ = ((c+δ*d)*nrm ν f)*nrm γ G := by ring
       _ ≤ ((c+δ*d)*nrm ν f)*((a*b)*nrm ν g) :=
         mul_le_mul_of_nonneg_left gn (mul_nonneg (add_nonneg hc (mul_nonneg hδ hd)) (nrm_nonneg _ _))
       _ = _ := by ring
end Abstract

variable {p : ℕ} [Fact p.Prime]

theorem literalMean_abs (v : ZMod p×ZMod p→ℝ) : |literalMean v|≤nrm ((fieldLaw p).product (fieldLaw p)) v := by
  have e : (fieldLaw p).expect (diagonalVector v)=literalMean v := (fieldLaw p).expect_const_mul _ _
  rw [←e]
  exact (Cuts.abs_expect_le_nrm _ _).trans (diagonalVector_norm v)

def markedCore (s : Bool) : Finset (Fin 4) := if s then {2,3} else {0,1}
noncomputable def coreMark (s : Bool) := coreFeature (p:=p) (markedCore s)
noncomputable def privateMark := pairFeature (p:=p) univ

theorem core_mark_eq (s : Bool) (c : CoreT (ZMod p)) : coreMark s c=PairTransform.kernel (CoreFibre.corePair s c) := by
  funext z
  unfold coreMark coreFeature PairTransform.kernel psiP;rw [CoreFibre.corePair_val]
  cases s <;> simp [markedCore,CoreFibre.pairAt,Sarkozy.SpectralD.StarMatrix.psi,Sarkozy.SpectralC.chiRe,chi]

theorem private_mark_eq (a : PairT (ZMod p)) : privateMark a=PairTransform.kernel a := by
  funext z
  simp [privateMark,Expansion.pairFeature,PairTransform.kernel,psiP,Sarkozy.SpectralD.StarMatrix.psi,
    Sarkozy.SpectralC.chiRe,chi,Fin.prod_univ_two]

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def massMean (F : Full p→ℝ) := (fullLaw p).expect (fun x=>rmass x.1*F x)

theorem massMean_H (F : Full p→ℝ) : massMean (H F)=0 := by
  simp only [massMean,fullLaw,FiniteLaw.expect_product,FiniteLaw.expect_const_mul]
  change coreLaw.expect (fun c=>rmass c*corePart (H F) c)=0
  simp only [corePart_H,mul_zero,FiniteLaw.expect_const]

theorem massMean_P (ha : aNorm p≠0) (F : Full p→ℝ) : massMean (P F)=0 := by
  simp only [massMean,fullLaw,FiniteLaw.expect_product,FiniteLaw.expect_const_mul,P,Pi.add_apply,coreLift,pairLift,
    FiniteLaw.expect_add,FiniteLaw.expect_const,mean_v,mul_zero,add_zero]
  exact u_orthogonal ha F

theorem weighted_test_mean (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (f : Full p→ℝ) (hf : massMean f=0) : |(fullLaw p).expect f|≤(5*rad p)*nrm (fullLaw p) f := by
  let ν := fullLaw p
  let m := fun x : Full p=>rmass x.1-1
  have b : nrm ν m≤5*rad p := by
    change nrm (fullLaw p) (coreLift (fun c=>rmass c-1))≤_
    rw [lift_norm_core]
    exact (mass_variation h3 (by omega) w ao).trans (Uniform.primeRange (show 2^24≤p by omega)).dA
  have e : ip ν m f= -(ν.expect f) := by
    simp only [ip,m,sub_mul,one_mul,FiniteLaw.expect_sub];change massMean f-_=_
    rw [hf]; ring
  have h := (abs_ip_le ν m f).trans (mul_le_mul_of_nonneg_right b (nrm_nonneg _ _))
  rwa [e,abs_neg] at h
end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
