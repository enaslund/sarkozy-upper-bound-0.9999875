module

public import Supplement.SelectedMiddleL20CoreBlockNorm

/-! Sharp singular values of the two signed feature sums in the protected off-diagonal block. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.L20Cap Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralC.TwoLabel
open Sarkozy.PositiveRoots.CoherentFrame

variable {p : ℕ} [Fact p.Prime]

private theorem point_action (a : ZMod p) (h : ZMod p→ℝ) :
    (fieldLaw p).expect (fun z => point a z*h z)=h a := by
  rw [←point_test h a]
  exact FiniteLaw.expect_congr _ fun z => by rw [point_symm]; ring

theorem signed_action (C : CoreT (ZMod p)) (h : ZMod p→ℝ) :
    recOp (fieldLaw p) signedPoints h C=
      -(h (C.val 0)+h (C.val 1)-h (C.val 2)-h (C.val 3)) := by
  unfold recOp signedPoints
  simp only [sum_mul,mul_assoc,Sarkozy.Peyre.expect_sum,FiniteLaw.expect_const_mul,point_action]
  norm_num [Fin.sum_univ_four,sgn]; ring

theorem signed_norm [Nonempty (CoreT (ZMod p))] (h3 : p%4=3) (h : ZMod p→ℝ) :
    nrm coreLaw (recOp (fieldLaw p) signedPoints h)≤
      (2*Real.sqrt (1/(1-(p:ℝ)⁻¹)))*nrm (fieldLaw p) h := by
  let μ := fieldLaw p
  let u := center μ h
  let V (C : CoreT (ZMod p)) := (u (C.val 0)+u (C.val 1)-u (C.val 2)-u (C.val 3))/2
  have e : recOp μ signedPoints h=(fun C => (-2)*V C) := by
    funext C; rw [signed_action]; dsimp only [V,u,center]; ring
  have H := uvec_sq (JointRows.PaleyGauss.chi_neg_one h3) (by rw [ZMod.ringChar_zmod_n]; omega) u
    (field_sum_zero u (expect_center μ h))
  rw [ZMod.card,←field_norm_sq_sum] at H
  have hd : 0≤1/(1-(p:ℝ)⁻¹) := by positivity [sub_pos.mpr (prime_q_lt_one (p:=p))]
  have hv : nrm coreLaw V≤Real.sqrt (1/(1-(p:ℝ)⁻¹))*nrm μ u := by
    apply nrm_le_of_sq_le _ _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hd,nrm_sq_expect]; exact H.le
  rw [e,nrm_smul,abs_neg,abs_two]
  calc
    _ ≤ 2*(Real.sqrt (1/(1-(p:ℝ)⁻¹))*nrm μ u) := by gcongr
    _ ≤ 2*(Real.sqrt (1/(1-(p:ℝ)⁻¹))*nrm μ h) := by gcongr; exact nrm_center_le μ h
    _ = _ := by ring

private theorem R_eq (h3 : p%4=3) (h : ZMod p→ℝ) (a : ZMod p) : R a h=(-1)*CorePin.Stars.one h a := by
  unfold R CorePin.Stars.one; rw [←FiniteLaw.expect_const_mul]
  exact FiniteLaw.expect_congr _ fun z => by rw [chi_sub_comm (JointRows.PaleyGauss.chi_neg_one h3) a z]; ring

theorem chiSum_norm [Nonempty (PairT (ZMod p))] (h3 : p%4=3) (h : ZMod p→ℝ) :
    nrm pairLaw (recOp (fieldLaw p) chiSum h)≤(Real.sqrt 2*rp p)*nrm (fieldLaw p) h := by
  let μ := fieldLaw p
  let T := fun a => R a h
  have ht : μ.expect T=0 := by
    simp only [T,R_eq h3,FiniteLaw.expect_const_mul,CorePin.Stars.one_mean h3,mul_zero,μ]
  have hn : nrm μ T≤rp p*nrm μ h := by
    rw [show T=(fun a => (-1)*CorePin.Stars.one h a) from funext (R_eq h3 h),nrm_smul,abs_neg,abs_one,one_mul]
    simpa only [CorePin.Stars.r,Real.sqrt_inv,rp,μ] using CorePin.Stars.one_norm h3 h
  have e : recOp μ chiSum h=(fun b => Real.sqrt 2*recOp μ pairVKernel T b) := by
    funext b; rw [pairV_action,ht,mul_zero,sub_zero,mul_comm (Real.sqrt 2),div_mul_cancel₀ _ (by positivity)]
    unfold recOp chiSum T R; simp only [add_mul,FiniteLaw.expect_add,μ]
  rw [e,nrm_smul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left ((pairV_norm T).trans hn) (Real.sqrt_nonneg _)).trans_eq (by ring)

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
