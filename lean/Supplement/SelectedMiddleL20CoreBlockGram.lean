module

public import Supplement.SelectedMiddleL20CoreBlockParameters

/-! Split the auxiliary constant label from the W and Z Grams in the core protected block. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.L20Cap Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralC.TwoLabel
open Sarkozy.PositiveRoots.CoherentFrame

variable {p : ℕ} [Fact p.Prime]

noncomputable def Z (C : CoreT (ZMod p)) := coreZKernel C.val

theorem corePoints_physical (C : CoreT (ZMod p)) (z : ZMod p) : corePoints C z=2*coreWKernel C z+4 := by
  unfold corePoints coreWKernel centeredPointKernel point
  rw [Finset.sum_sub_distrib]; simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem Kz_physical (C : CoreT (ZMod p)) (z : ZMod p) : Kz z C.val=(Real.sqrt 15*rp p)*Z C z+Kbar C.val := by
  have hp : (0:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).pos
  have hd : Real.sqrt 15*rp p≠0 := by unfold rp; positivity
  unfold Z coreZKernel
  rw [mul_comm (Real.sqrt 15*rp p),div_mul_cancel₀ _ hd,sub_add_cancel]

private theorem affine_gram {A : Type*} [Fintype A] (μ : FiniteLaw A) (f g : A→ℝ) (s t c d : ℝ)
    (hf : μ.expect f=0) (hg : μ.expect g=0) :
    μ.expect (fun z => (s*f z+c)*(t*g z+d))=(s*t)*μ.expect (fun z => f z*g z)+c*d := by
  have h (z : A) : (s*f z+c)*(t*g z+d)=(s*t)*(f z*g z)+(s*d)*f z+(c*t)*g z+c*d := by ring
  rw [μ.expect_congr h]
  simp only [FiniteLaw.expect_add,FiniteLaw.expect_const,FiniteLaw.expect_const_mul,hf,hg,mul_zero,add_zero]

theorem core_gram [Nonempty (PairT (ZMod p))] (h3 : p%4=3) (C D : CoreT (ZMod p)) :
    corePart (fun x => corePart (B x) D) C=
      (4*(p:ℝ)⁻¹*(1-(p:ℝ)⁻¹)^2)*gram coreWKernel coreWKernel C D+
      (60*(p:ℝ)⁻¹^2)*gram Z Z C D+
      16*(p:ℝ)⁻¹*(1-(p:ℝ)⁻¹)^2+(4*(p:ℝ)⁻¹)*(Kbar C.val*Kbar D.val) := by
  rw [core_core_block h3]
  let μ := fieldLaw p
  have eW : μ.expect (fun z => corePoints C z*corePoints D z)=4*gram coreWKernel coreWKernel C D+16 := by
    simp only [corePoints_physical]
    convert affine_gram μ (coreWKernel C) (coreWKernel D) 2 2 4 4 (coreW_mean_zero C) (coreW_mean_zero D) using 1; norm_num [gram,μ]
  have eZ : μ.expect (fun z => Kz z C.val*Kz z D.val)=15*(p:ℝ)⁻¹*gram Z Z C D+Kbar C.val*Kbar D.val := by
    simp only [Kz_physical]
    rw [affine_gram μ (Z C) (Z D) _ _ _ _ (coreZKernel_mean_zero _) (coreZKernel_mean_zero _)]
    have hs : (Real.sqrt 15*rp p)*(Real.sqrt 15*rp p)=15*(p:ℝ)⁻¹ := by
      rw [←sq,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤15),rp_sq]
    rw [hs]; rfl
  change _*μ.expect _=_
  simp only [mul_assoc ((1-(p:ℝ)⁻¹)^2),mul_assoc (4:ℝ),FiniteLaw.expect_add,FiniteLaw.expect_const_mul,eW,eZ]
  ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
