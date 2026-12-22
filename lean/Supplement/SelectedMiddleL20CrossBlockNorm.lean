module

public import Supplement.SelectedMiddleL20CrossBlockFeatures

/-! The protected off-diagonal block has the manuscript's X price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
open Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralC.TwoLabel
open Sarkozy.PositiveRoots.CoherentFrame

private theorem gram_shift {A : Type*} [Fintype A] (μ : FiniteLaw A) (f g : A→ℝ) (s c t : ℝ) (h : μ.expect g=0) :
    μ.expect (fun z => (s*f z+c)*(t*g z))=(s*t)*μ.expect (fun z => f z*g z) := by
  rw [μ.expect_congr (fun z => show (s*f z+c)*(t*g z)=(s*t)*(f z*g z)+(c*t)*g z by ring)]
  rw [FiniteLaw.expect_add,FiniteLaw.expect_const_mul,FiniteLaw.expect_const_mul,h,mul_zero,add_zero]

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem cross_gram (h3 : p%4=3) (C : CoreT (ZMod p)) (b : PairT (ZMod p)) :
    corePart (fun x => privatePart (B x) b) C=
      (4*(p:ℝ)⁻¹*(1-(p:ℝ)⁻¹)*k p)*gram signedPoints chiSum C b+
      (8*(p:ℝ)⁻¹*(1-(p:ℝ)⁻¹)*k p*rp p)*gram coreWKernel pairEKernel C b+
      (2*Real.sqrt 30*(p:ℝ)⁻¹*rp p*kPrime p)*gram Z pairVKernel C b := by
  rw [core_private_block h3]
  let μ := fieldLaw p
  have we : μ.expect (fun z => corePoints C z*chiPair b z)=(2*rp p)*gram coreWKernel pairEKernel C b := by
    simp only [corePoints_physical,chiPair_physical]
    exact gram_shift μ _ _ _ _ _ (pairE_mean_zero (by omega) b)
  have zv : μ.expect (fun z => Kz z C.val*pairPoints b z)=(Real.sqrt 30*rp p)*gram Z pairVKernel C b := by
    simp only [Kz_physical,pairPoints_physical]
    rw [gram_shift μ _ _ _ _ _ (pairV_mean_zero b)]
    have hr : Real.sqrt 15*Real.sqrt 2=Real.sqrt 30 := by rw [←Real.sqrt_mul (by norm_num : (0:ℝ)≤15)]; norm_num
    change _*_=(Real.sqrt 30*rp p)*_
    rw [mul_right_comm (Real.sqrt 15) (rp p),hr]; rfl
  change _*μ.expect _=_
  simp only [mul_assoc (2*kPrime p),FiniteLaw.expect_add,FiniteLaw.expect_const_mul,we,zv]
  change _*(_*(gram signedPoints chiSum C b+_)+_)=_
  ring

private theorem form_three {X Y : Type*} [Fintype X] [Fintype Y] (α : FiniteLaw X) (β : FiniteLaw Y)
    (K L M : X→Y→ℝ) (a b c : ℝ) (f : X→ℝ) (g : Y→ℝ) :
    kernelForm α β (fun x y => a*K x y+b*L x y+c*M x y) f g=
      a*kernelForm α β K f g+b*kernelForm α β L f g+c*kernelForm α β M f g := by
  simp only [kernelForm_apply,add_mul,mul_assoc,FiniteLaw.expect_add,FiniteLaw.expect_const_mul,mul_add,
    mul_left_comm (f _),FiniteLaw.expect_const_mul]

noncomputable def crossPrice (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] :=
  8*(p:ℝ)⁻¹*rp p*(Real.sqrt (2/(1-(p:ℝ)⁻¹))+1)+
    2*Real.sqrt 30*(p:ℝ)⁻¹*rp p*(1+eta p)*Real.sqrt (zSquared p)

theorem cross_block_bound (h3 : p%4=3) (w : Target.Weil) (f : CoreT (ZMod p)→ℝ) (g : PairT (ZMod p)→ℝ) :
    |kernelForm coreLaw pairLaw (fun C b => corePart (fun x => privatePart (B x) b) C) f g|≤
      crossPrice p*nrm coreLaw f*nrm pairLaw g := by
  let q := (p:ℝ)⁻¹
  let r := rp p
  let d := 1-q
  let U := Real.sqrt (1/d)
  let S := Real.sqrt (zSquared p)
  let F0 := nrm coreLaw f
  let G0 := nrm pairLaw g
  have hq : 0≤q := by dsimp [q]; positivity
  have hd : 0<d := sub_pos.mpr (prime_q_lt_one (p:=p))
  have hd1 : d≤1 := sub_le_self _ hq
  have hr : 0≤r := rp_nonneg
  have hS : 0≤S := Real.sqrt_nonneg _
  have hU : 0≤U := Real.sqrt_nonneg _
  have hf : 0≤F0 := nrm_nonneg _ _
  have hg : 0≤G0 := nrm_nonneg _ _
  have hw (h : ZMod p→ℝ) : nrm coreLaw (recOp (fieldLaw p) coreWKernel h)≤1*nrm (fieldLaw p) h := by simpa only [one_mul] using coreW_norm h3 h
  have hv (h : ZMod p→ℝ) : nrm pairLaw (recOp (fieldLaw p) pairVKernel h)≤1*nrm (fieldLaw p) h := by simpa only [one_mul] using pairV_norm h
  have he (h : ZMod p→ℝ) : nrm pairLaw (recOp (fieldLaw p) pairEKernel h)≤1*nrm (fieldLaw p) h := by simpa only [one_mul] using pairE_norm (by omega : p≠2) h
  have hSR := gram_form_norm coreLaw pairLaw signedPoints chiSum (by positivity) (by positivity) (signed_norm h3) (chiSum_norm h3) f g
  have hWE := gram_form_norm coreLaw pairLaw coreWKernel pairEKernel (by norm_num) (by norm_num) hw he f g
  have hZV := gram_form_norm coreLaw pairLaw Z pairVKernel (Real.sqrt_nonneg _) (by norm_num) (physical_Z_norm h3) hv f g
  change _≤((2*U)*(Real.sqrt 2*r))*F0*G0 at hSR
  change _≤(S*1)*F0*G0 at hZV
  change _≤(1*1)*F0*G0 at hWE
  have hdU : Real.sqrt 2*U=Real.sqrt (2/d) := by rw [←Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]; congr 1; ring
  rw [funext (fun C => funext (cross_gram h3 C)),form_three]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  change abs ((4*q*d*k p)*_)+abs ((8*q*d*k p*r)*_)+abs ((2*Real.sqrt 30*q*r*kPrime p)*_) ≤ _
  simp only [abs_mul,abs_of_nonneg hq,abs_of_nonneg hd.le,abs_of_nonneg hr,abs_of_nonneg (Real.sqrt_nonneg _),abs_two,abs_of_nonneg (by norm_num : (0:ℝ)≤4),abs_of_nonneg (by norm_num : (0:ℝ)≤8)]
  calc
    _ ≤ (4*q*1*1)*(((2*U)*(Real.sqrt 2*r))*F0*G0)+
        (8*q*1*1*r)*((1*1)*F0*G0)+(2*Real.sqrt 30*q*r*(1+eta p))*((S*1)*F0*G0) := by
      have H (t : ℝ) (ht : 0≤t) : t*q*d*|k p|≤t*q*1*1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hd1 (mul_nonneg ht hq)) abs_k (abs_nonneg _) (by positivity)
      have HS := mul_le_mul (H 4 (by norm_num)) hSR (abs_nonneg _) (by positivity)
      have HW := mul_le_mul (mul_le_mul_of_nonneg_right (H 8 (by norm_num)) hr) hWE (abs_nonneg _) (by positivity)
      have HZ := mul_le_mul (mul_le_mul_of_nonneg_left (abs_kPrime h3 w) (by positivity : 0≤2*Real.sqrt 30*q*r)) hZV (abs_nonneg _) (by unfold eta; positivity)
      exact add_le_add (add_le_add HS HW) HZ
    _ = _ := by unfold crossPrice; change _=(8*q*r*(Real.sqrt (2/d)+1)+2*Real.sqrt 30*q*r*(1+eta p)*S)*F0*G0; rw [←hdU]; ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
