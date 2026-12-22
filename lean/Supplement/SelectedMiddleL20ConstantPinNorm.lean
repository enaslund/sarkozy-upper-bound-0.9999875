module

public import Supplement.SelectedMiddleL20PinFeatureMoments

/-! Uniform full-space operator norm of the twenty constant pin kernels
before their sharper compression to the protected subspaces. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.L20Cap Sarkozy.SpectralC.TwoLabel
open PrivatePin (Full fullLaw)

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem core_entry_norm (h3 : p%4=3) (e : Fin 4×Fin 4) (f g : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) (coreConstant e) f g|≤
      (4*(p:ℝ)⁻¹)*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  rw [core_form,abs_mul,abs_of_nonneg (by positivity : 0≤(p:ℝ)⁻¹)]
  have hi := nrm_recAdj_le (fullLaw p) (fieldLaw p) (F e.1 e.2) (by norm_num) (F_norm h3 e.1 e.2) f
  have hj := nrm_recAdj_le (fullLaw p) (fieldLaw p) (F e.2 e.1) (by norm_num) (F_norm h3 e.2 e.1) g
  apply (mul_le_mul_of_nonneg_left ((abs_ip_le _ _ _).trans (mul_le_mul hi hj (nrm_nonneg _ _) (mul_nonneg (by norm_num) (nrm_nonneg _ _)))) (by positivity)).trans_eq
  ring

theorem private_entry_norm (h3 : p%4=3) (w : Target.Weil) (e : Fin 2×Fin 2) (f g : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) (privateConstant e) f g|≤
      ((16*(1+eta p))*(p:ℝ)⁻¹)*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  rw [private_form,abs_mul,abs_of_nonneg (by positivity : 0≤(p:ℝ)⁻¹)]
  let c := Real.sqrt (16*(1+eta p))
  have hc : 0≤c := Real.sqrt_nonneg _
  have hcs : c^2=16*(1+eta p) := Real.sq_sqrt (by unfold eta; positivity)
  have hi := nrm_recAdj_le (fullLaw p) (fieldLaw p) (G e.1) hc (G_norm h3 w e.1) f
  have hj := nrm_recAdj_le (fullLaw p) (fieldLaw p) (G e.2) hc (G_norm h3 w e.2) g
  apply (mul_le_mul_of_nonneg_left ((abs_ip_le _ _ _).trans (mul_le_mul hi hj (nrm_nonneg _ _) (mul_nonneg hc (nrm_nonneg _ _)))) (by positivity)).trans_eq
  rw [←hcs]; ring

/-- B of the protected-subspace Schur argument. -/
noncomputable def B (x y : Full p) := (∑ e,coreConstant e x y)+(∑ e,privateConstant e x y)

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem soft_minus_B (x y : Full p) : constantPinKernel x y=Ksoft x y-B x y := by
  unfold constantPinKernel B; ring

noncomputable def bPrice (p : ℕ) := 64*(p:ℝ)⁻¹*(2+eta p)

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
private theorem sum_entries {I : Type*} [Fintype I] (ν : FiniteLaw (Full p)) (K : I→Full p→Full p→ℝ)
    (f g : Full p→ℝ) : kernelForm ν ν (fun x y => ∑ i,K i x y) f g=∑ i,kernelForm ν ν (K i) f g := by
  simp only [kernelForm_apply,sum_mul,Sarkozy.Peyre.expect_sum,mul_sum]

/-- The manuscript's global b_B=64q(2+η), now proved on the independent
physical half. It also controls the contribution from the unprotected
complement in each Schur step. -/
theorem norm_B (h3 : p%4=3) (w : Target.Weil) (f g : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) B f g|≤bPrice p*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  unfold B
  rw [PositiveRoots.Layer.kernelForm_add_kernel,sum_entries,sum_entries]
  have hc := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) (fun e _ => core_entry_norm h3 e f g))
  have hb := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) (fun e _ => private_entry_norm h3 w e f g))
  apply ((abs_add_le _ _).trans (add_le_add hc hb)).trans_eq
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,bPrice]
  ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
