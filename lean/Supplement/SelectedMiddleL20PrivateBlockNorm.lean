module

public import Supplement.SelectedMiddleL20ProtectedBlocks
public import Sarkozy.PositiveRoots.CoherentElementaryNorms
public import Sarkozy.Cuts.FeatureComposition

/-! The paper's A₁ estimate for the complete private-private protected block. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
open Finset Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.L20Cap Sarkozy.SpectralC Sarkozy.SpectralC.TwoLabel
open Sarkozy.PositiveRoots.CoherentFrame Sarkozy.SpectralD

private theorem coefficient_norm {X : Type*} [Fintype X] (μ : FiniteLaw X) (f g : X→ℝ) :
    |ip μ f g/nrm μ f|≤nrm μ g := by
  by_cases h : nrm μ f=0
  · simp only [h,div_zero,abs_zero,nrm_nonneg]
  · have hn := lt_of_le_of_ne (nrm_nonneg μ f) (Ne.symm h)
    rw [abs_div,abs_of_pos hn,div_le_iff₀ hn,mul_comm]
    exact abs_ip_le μ f g

variable {p : ℕ} [Fact p.Prime] [Nonempty (PairT (ZMod p))] [Nonempty (CoreT (ZMod p))]

theorem abs_k : |k p|≤1 := by
  have H := coefficient_norm (coreLaw (F:=ZMod p)) rmass (fun _ => 1)
  simpa only [k,aNorm,Recentering.ip,mul_one,nrm_one] using H

theorem abs_kPrime (h3 : p%4=3) (w : Target.Weil) : |kPrime p|≤1+eta p := by
  apply (coefficient_norm (coreLaw (F:=ZMod p)) rmass (fun C => Kbar C.val)).trans
  apply Cuts.nrm_le_of_abs_le _ (by unfold eta; positivity)
  intro C
  have h := Kbar_dev (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega) (weilBound_of_target w p (by omega)) C.property.1
  rw [ZMod.card] at h
  have hk : |Kbar C.val|≤|Kbar C.val-1|+1 := by simpa only [sub_add_cancel,abs_one] using abs_add_le (Kbar C.val-1) 1
  unfold eta
  linarith

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem chiPair_physical (b : PairT (ZMod p)) (z : ZMod p) : chiPair b z=rp p*pairEKernel b z := by
  have hp : (0:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).pos
  have hr : rp p≠0 := by unfold rp; positivity
  unfold chiPair pairEKernel; field_simp

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem pairPoints_physical (b : PairT (ZMod p)) (z : ZMod p) : pairPoints b z=Real.sqrt 2*pairVKernel b z := by
  unfold pairPoints pairVKernel
  rw [Fin.sum_univ_two]
  change (point b.val.1 z-1)+(point b.val.2 z-1)=_
  unfold point centeredPointKernel; field_simp

noncomputable def gram {X Y : Type*} (K : X→ZMod p→ℝ) (L : Y→ZMod p→ℝ) (x : X) (y : Y) :=
  (fieldLaw p).expect (fun z => K x z*L y z)

theorem private_gram (h3 : p%4=3) (b d : PairT (ZMod p)) :
    privatePart (fun x => privatePart (B x) d) b =
      (16*(p:ℝ)⁻¹^2*k p^2)*gram pairEKernel pairEKernel b d+
      (2*(p:ℝ)⁻¹*kPrime p^2)*gram pairVKernel pairVKernel b d := by
  rw [private_private_block h3]
  have hq := rp_sq (p:=p)
  have htwo := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have h (z : ZMod p) : 16*k p^2*chiPair b z*chiPair d z+kPrime p^2*pairPoints b z*pairPoints d z=
      (16*(p:ℝ)⁻¹*k p^2)*(pairEKernel b z*pairEKernel d z)+(2*kPrime p^2)*(pairVKernel b z*pairVKernel d z) := by
    simp only [chiPair_physical,pairPoints_physical]
    linear_combination (16*k p^2*pairEKernel b z*pairEKernel d z)*hq + (kPrime p^2*pairVKernel b z*pairVKernel d z)*htwo
  rw [FiniteLaw.expect_congr _ h,FiniteLaw.expect_add,FiniteLaw.expect_const_mul,FiniteLaw.expect_const_mul]
  unfold gram; ring

theorem private_block_norm (h3 : p%4=3) (w : Target.Weil) (f : PairT (ZMod p)→ℝ) :
    nrm pairLaw (recOp pairLaw (fun b d => privatePart (fun x => privatePart (B x) d) b) f)≤
      (2*(p:ℝ)⁻¹*(1+eta p)^2+16*(p:ℝ)⁻¹^2)*nrm pairLaw f := by
  let q := (p:ℝ)⁻¹
  have hq : 0≤q := by dsimp [q]; positivity
  have he (g : ZMod p→ℝ) : nrm pairLaw (recOp (fieldLaw p) pairEKernel g)≤1*nrm (fieldLaw p) g := by
    simpa only [one_mul] using pairE_norm (by omega : p≠2) g
  have hv (g : ZMod p→ℝ) : nrm pairLaw (recOp (fieldLaw p) pairVKernel g)≤1*nrm (fieldLaw p) g := by
    simpa only [one_mul] using pairV_norm g
  have E : nrm pairLaw (recOp pairLaw (gram pairEKernel pairEKernel) f)≤nrm pairLaw f := by
    unfold gram
    simpa only [one_mul] using nrm_featureComposition pairLaw pairLaw (fieldLaw p) pairEKernel pairEKernel
      (by norm_num) (by norm_num) he he f
  have V : nrm pairLaw (recOp pairLaw (gram pairVKernel pairVKernel) f)≤nrm pairLaw f := by
    unfold gram
    simpa only [one_mul] using nrm_featureComposition pairLaw pairLaw (fieldLaw p) pairVKernel pairVKernel
      (by norm_num) (by norm_num) hv hv f
  have hk : k p^2≤1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg (k p)) abs_k 2
  have hk' : kPrime p^2≤(1+eta p)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_kPrime h3 w) 2
  rw [funext (fun b => funext (private_gram h3 b)),recOp_kernel_add,recOp_kernel_smul,recOp_kernel_smul]
  apply (nrm_add_le _ _ _).trans
  change _≤(2*q*(1+eta p)^2+16*q^2)*_
  rw [nrm_smul,nrm_smul,abs_of_nonneg (by positivity : 0≤16*q^2*k p^2),abs_of_nonneg (by positivity : 0≤2*q*kPrime p^2)]
  calc
    _ ≤ (16*q^2*1)*nrm pairLaw f+(2*q*(1+eta p)^2)*nrm pairLaw f := by
      exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hk (by positivity)) E (nrm_nonneg _ _) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left hk' (by positivity)) V (nrm_nonneg _ _) (by positivity))
    _ = _ := by ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
