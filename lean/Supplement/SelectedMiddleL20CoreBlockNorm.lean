module

public import Supplement.SelectedMiddleL20CoreBlockGram
public import Sarkozy.PositiveRoots.Sanity

/-! The core diagonal price, including both constant-label kernels on the orthogonal complement of a. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
open Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralC.TwoLabel
open Sarkozy.PositiveRoots.CoherentFrame

variable {p : ℕ} [Fact p.Prime]

theorem gram_form_norm {X Y : Type*} [Fintype X] [Fintype Y] (α : FiniteLaw X) (β : FiniteLaw Y)
    (K : X→ZMod p→ℝ) (L : Y→ZMod p→ℝ) {u v : ℝ} (hu : 0≤u) (hv : 0≤v)
    (hK : ∀ h,nrm α (recOp (fieldLaw p) K h)≤u*nrm (fieldLaw p) h)
    (hL : ∀ h,nrm β (recOp (fieldLaw p) L h)≤v*nrm (fieldLaw p) h) (f : X→ℝ) (g : Y→ℝ) :
    |kernelForm α β (gram K L) f g|≤(u*v)*nrm α f*nrm β g := by
  have H := nrm_featureComposition α β (fieldLaw p) K L hu hv hK hL g
  rw [kernelForm_apply]
  apply (abs_ip_le α f (recOp β (gram K L) g)).trans
  calc
    _ ≤ nrm α f*((u*v)*nrm β g) := mul_le_mul_of_nonneg_left H (nrm_nonneg _ _)
    _ = _ := by ring

private theorem rank_one {X : Type*} [Fintype X] (μ : FiniteLaw X) (a f : X→ℝ) :
    kernelForm μ μ (fun x y => a x*a y) f f=ip μ a f ^ 2 := by
  rw [kernelForm_apply]
  simp only [mul_assoc,FiniteLaw.expect_const_mul]
  unfold ip
  rw [show (fun x => f x*(a x*μ.expect (fun y => a y*f y)))=(fun x => (a x*f x)*μ.expect (fun y => a y*f y)) from funext (fun _ => by ring),FiniteLaw.expect_mul_const,sq]

private theorem mean_sub {X : Type*} [Fintype X] (μ : FiniteLaw X) (a f : X→ℝ) :
    ip μ (fun x => a x-1) f=ip μ a f-μ.expect f := by
  unfold ip; simp only [sub_mul,one_mul,FiniteLaw.expect_sub]

variable [Nonempty (PairT (ZMod p))] [Nonempty (CoreT (ZMod p))]

theorem constant_labels (h3 : p%4=3) (h7 : 7<p) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (f : CoreT (ZMod p)→ℝ) (hf : ip coreLaw rmass f=0) :
    |coreLaw.expect f|≤dA p*nrm coreLaw f ∧
    |ip coreLaw (fun C => Kbar C.val) f|≤(eta p+dA p)*nrm coreLaw f := by
  have hA := mass_variation h3 h7 w ao
  have h1 := abs_ip_le coreLaw (fun C : CoreT (ZMod p) => rmass C-1) f
  rw [mean_sub,hf,zero_sub,abs_neg] at h1
  have hmean := h1.trans (mul_le_mul_of_nonneg_right hA (nrm_nonneg _ _))
  have hd : nrm coreLaw (fun C : CoreT (ZMod p) => Kbar C.val-1)≤eta p := by
    apply Cuts.nrm_le_of_abs_le _ (by unfold eta; positivity)
    intro C
    simpa only [ZMod.card,eta] using Kbar_dev (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega)
      (Labellings.weilBound_of_target w p (by omega)) C.property.1
  have hK := (abs_ip_le coreLaw (fun C : CoreT (ZMod p) => Kbar C.val-1) f).trans
    (mul_le_mul_of_nonneg_right hd (nrm_nonneg _ _))
  rw [mean_sub] at hK
  refine ⟨hmean,?_⟩
  have h := abs_add_le (ip coreLaw (fun C : CoreT (ZMod p) => Kbar C.val) f-coreLaw.expect f) (coreLaw.expect f)
  rw [sub_add_cancel] at h
  exact h.trans ((add_le_add hK hmean).trans_eq (by ring))

theorem core_block_bound (h3 : p%4=3) (h7 : 7<p) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (f : CoreT (ZMod p)→ℝ) (hf : ip coreLaw rmass f=0) :
    kernelForm coreLaw coreLaw (fun C D => corePart (fun x => corePart (B x) D) C) f f ≤
      (4*(p:ℝ)⁻¹+60*(p:ℝ)⁻¹^2*zSquared p+16*(p:ℝ)⁻¹*dA p^2+4*(p:ℝ)⁻¹*(eta p+dA p)^2)*nrm coreLaw f^2 := by
  let q := (p:ℝ)⁻¹
  let n := nrm coreLaw f
  have hq : 0≤q := by dsimp [q]; positivity
  have hn : 0≤n := nrm_nonneg _ _
  have ht : (1-q)^2≤1 := by nlinarith only [mul_nonneg hq (sub_nonneg.mpr (prime_q_lt_one (p:=p)).le),hq]
  have hw (h : ZMod p→ℝ) : nrm coreLaw (recOp (fieldLaw p) coreWKernel h)≤1*nrm (fieldLaw p) h := by
    simpa only [one_mul] using coreW_norm h3 h
  have W : kernelForm coreLaw coreLaw (gram coreWKernel coreWKernel) f f≤n^2 := by
    apply (le_abs_self _).trans
    simpa only [one_mul,n,sq] using gram_form_norm coreLaw coreLaw coreWKernel coreWKernel (by norm_num) (by norm_num) hw hw f f
  have Zb : kernelForm coreLaw coreLaw (gram Z Z) f f≤zSquared p*n^2 := by
    apply (le_abs_self _).trans
    exact (gram_form_norm coreLaw coreLaw Z Z (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (physical_Z_norm h3) (physical_Z_norm h3) f f).trans_eq
      (by rw [Real.mul_self_sqrt zSquared_nonneg]; dsimp only [n]; ring)
  obtain ⟨m,t⟩ := constant_labels h3 h7 w ao f hf
  have m2 := pow_le_pow_left₀ (abs_nonneg _) m 2
  have t2 := pow_le_pow_left₀ (abs_nonneg _) t 2
  simp only [sq_abs,mul_pow] at m2 t2
  rw [funext (fun C => funext (core_gram h3 C))]
  simp only [L20Cap.kernelForm_add_kernel,PositiveRoots.kernelForm_smul,PositiveRoots.kernelForm_const,rank_one]
  change 4*q*(1-q)^2*_+(60*q^2)*_+_*_+4*q* _ ≤ _
  have hW := mul_le_mul_of_nonneg_left W (by positivity : 0≤4*q*(1-q)^2)
  have hZ := mul_le_mul_of_nonneg_left Zb (by positivity : 0≤60*q^2)
  have hM := mul_le_mul_of_nonneg_left m2 (by positivity : 0≤16*q*(1-q)^2)
  have hT := mul_le_mul_of_nonneg_left t2 (by positivity : 0≤4*q)
  have hx := mul_le_mul_of_nonneg_right ht (by positivity : 0≤4*q*n^2)
  have hy := mul_le_mul_of_nonneg_right ht (by positivity : 0≤16*q*dA p^2*n^2)
  dsimp only [q,n] at *
  nlinarith only [hW,hZ,hM,hT,hx,hy]

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
