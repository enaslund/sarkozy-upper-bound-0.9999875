module

public import Supplement.SelectedMiddleCoherentRankFactor

/-! Signed centered price on each of the thirteen pure physical rank/star
traces. The two old rectangle components are the normalized Z–V and W–E
factorizations from the paper. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.L20Cap Sarkozy.Labellings
open Sarkozy.SpectralC.TwoLabel Sarkozy.PartV.CoherentDictionary Sarkozy.PositiveRoots.CoherentFrame
open Protected.PrivatePin (fullLaw)
open PairTransform (rowMass_abs)
variable {p : ℕ} [Fact p.Prime]

noncomputable def zCore (C : CoreT (ZMod p)) := coreZKernel C.val
noncomputable def pureKernel (S : Support) (L : CoreT (ZMod p)→ZMod p→ℝ) (P : PairT (ZMod p)→ZMod p→ℝ) (x y : Full p) :=
  ip ((fieldLaw p).product (fieldLaw p))
    (fun q => coreFeature (coreSupport true S) x.1 q.1*L x.1 q.2)
    (fun q => coreFeature (coreSupport false S) y.1 q.1*P y.2 q.2)

theorem pureKernel_product (S : Support) (L : CoreT (ZMod p)→ZMod p→ℝ) (P : PairT (ZMod p)→ZMod p→ℝ) (x y : Full p) :
    pureKernel S L P x y=ip (fieldLaw p) (coreFeature (coreSupport true S) x.1) (coreFeature (coreSupport false S) y.1)*
      ip (fieldLaw p) (L x.1) (P y.2) := by
  let π := fieldLaw p
  simp only [pureKernel,ip,FiniteLaw.expect_product,←FiniteLaw.expect_mul_const]
  apply π.expect_congr; intro z
  rw [←FiniteLaw.expect_const_mul]
  apply π.expect_congr; intro v; ring

variable [Nonempty (PairT (ZMod p))]
theorem pure_trace (S : Support) (hl : privateSupport true S=∅) (hr : privateSupport false S=∅) (x y : Full p) :
    traceTerm (swap rectangleStar rankArm) S x y=
      (Real.sqrt 30*pureKernel S zCore pairVKernel x y+2*pureKernel S coreWKernel pairEKernel x y)*rmass y.1 := by
  have h : chamberTrace S x y=ip (fieldLaw p) (coreFeature (coreSupport true S) x.1) (coreFeature (coreSupport false S) y.1) := by
    rw [chamberTrace_core]; simp only [hl,hr,Sarkozy.SpectralD.StarMatrix.psi,prod_empty,mul_one]; rfl
  rw [traceTerm,h,pureKernel_product,pureKernel_product]
  unfold swap rankArm rectangleStar
  change Real.sqrt p*((((rad p*Real.sqrt 30)*ip (fieldLaw p) (zCore x.1) (pairVKernel y.2)+
      (2*rad p)*ip (fieldLaw p) (coreWKernel x.1) (pairEKernel y.2))*rmass y.1)*_)=_
  linear_combination
    (Real.sqrt 30*ip (fieldLaw p) (zCore x.1) (pairVKernel y.2)+2*ip (fieldLaw p) (coreWKernel x.1) (pairEKernel y.2))*
    (rmass y.1*ip (fieldLaw p) (coreFeature (coreSupport true S) x.1) (coreFeature (coreSupport false S) y.1)) * rad_sqrt (p:=p)

variable [Nonempty (CoreT (ZMod p))]
theorem pure_rank_star (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : Target.FourCycle)
    (S : Support) (hl : privateSupport true S=∅) (hr : privateSupport false S=∅)
    (hS : 2≤(coreSupport true S).card) (hT : (coreSupport false S).Nonempty)
    (f g : Full p→ℝ) (hf : (fullLaw p).expect f=0) :
    |kernelForm (fullLaw p) (fullLaw p) (traceTerm (swap rectangleStar rankArm) S) f g| ≤
      (351*(p:ℝ)⁻¹)*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  let ν := fullLaw p
  let π := fieldLaw p
  let T := coreSupport true S
  let U := coreFeature (p:=p) (coreSupport false S)
  let G := fun y : Full p => rmass y.1*g y
  let A := pureKernel (p:=p) S zCore pairVKernel
  let B := pureKernel (p:=p) S coreWKernel pairEKernel
  have nn : 0≤1+23*rad p := by positivity [rad_pos (p:=p)]
  have gbound : nrm ν G ≤ (1+23*rad p)*nrm ν g := nrm_mul_le ν (fun y : Full p => rmass y.1) g nn (fun y => rowMass_abs (by omega) h3 w y.1)
  have hU := core_raw hp h3 w _ hT
  have a (F : ZMod p×ZMod p→ℝ) := rawZ_residual hp h3 w four T hS F
  have b (F : ZMod p×ZMod p→ℝ) := rawW_bound hp h3 T hS F
  have hA := rankfactor_norm coreLaw pairLaw π π (fun C q => coreFeature T C q.1*zCore C q.2) U pairVKernel
    (fun F => zCoefficient p T*literalMean F) (show 0≤25*rad p by positivity [rad_pos (p:=p)])
    (show 0≤(9/4)*rad p by positivity [rad_pos (p:=p)]) zero_le_one a hU (fun F => by rw [one_mul]; exact pairV_norm F) f G hf
  have hB := rankfactor_norm coreLaw pairLaw π π (fun C q => coreFeature T C q.1*coreWKernel C q.2) U pairEKernel
    (fun _ => 0) (show 0≤9*rad p by positivity [rad_pos (p:=p)]) (show 0≤(9/4)*rad p by positivity [rad_pos (p:=p)])
    zero_le_one (fun F => by simp only [sub_zero]; exact b F) hU (fun F => by rw [one_mul]; exact pairE_norm (by omega) F) f G hf
  have e : kernelForm ν ν (traceTerm (swap rectangleStar rankArm) S) f g =
      Real.sqrt 30*kernelForm ν ν A f G+2*kernelForm ν ν B f G := by
    rw [←kernelForm_smul,←kernelForm_smul,←Layer.kernelForm_add_kernel]
    simp only [kernelForm_apply,pure_trace S hl hr,A,B,G,mul_assoc]
  rw [e]
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos (by norm_num : (0:ℝ)<2)]
  change |kernelForm ν ν A f G| ≤ _ at hA
  change |kernelForm ν ν B f G| ≤ _ at hB
  apply (add_le_add (mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg _)) (mul_le_mul_of_nonneg_left hB (by norm_num))).trans
  have sr : Real.sqrt 30 ≤ 548/100 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have r0 := (rad_pos (p:=p)).le
  change Real.sqrt 30*(25*rad p*((9/4)*rad p)*1*nrm ν f*nrm ν G)+2*(9*rad p*((9/4)*rad p)*1*nrm ν f*nrm ν G) ≤ _
  have pp : 0≤rad p^2*nrm ν f := mul_nonneg (sq_nonneg _) (nrm_nonneg _ _)
  calc _ = (Real.sqrt 30*(25*(9/4))+2*(9*(9/4)))*(rad p^2*nrm ν f)*nrm ν G := by ring
       _ ≤ (548/100*(25*(9/4))+2*(9*(9/4)))*(rad p^2*nrm ν f)*((1+23*rad p)*nrm ν g) :=
         mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [sr]) pp) gbound (nrm_nonneg _ _) (by positivity)
       _ = ((548/100*(25*(9/4))+2*(9*(9/4)))*(1+23*rad p))*(rad p^2*nrm ν f*nrm ν g) := by ring
       _ ≤ 351*(rad p^2*nrm ν f*nrm ν g) := mul_le_mul_of_nonneg_right (by linarith only [rad_small hp]) (mul_nonneg pp (nrm_nonneg _ _))
       _ = _ := by rw [rad_sq]; ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
