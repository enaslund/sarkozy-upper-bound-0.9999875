module

public import Supplement.SelectedMiddleL20ProtectedBlocks

/-! The coordinate embeddings and their adjoints on the independent physical half. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.L20Cap Sarkozy.SpectralC.TwoLabel
open PrivatePin (Full fullLaw)

section Transport
variable {X Y U V : Type*} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]

theorem transport_block (α : FiniteLaw X) (β : FiniteLaw Y) (γ : FiniteLaw U) (δ : FiniteLaw V)
    (P : U→(X→ℝ)→ₗ[ℝ]ℝ) (Q : V→(Y→ℝ)→ₗ[ℝ]ℝ)
    (K : X→Y→ℝ) (f : X→ℝ) (g : Y→ℝ) (u : U→ℝ) (v : V→ℝ)
    (hp : ∀ F,ip α f F=γ.expect (fun c => u c*P c F))
    (hq : ∀ F,ip β g F=δ.expect (fun b => v b*Q b F)) :
    kernelForm α β K f g=kernelForm γ δ (fun c b => P c (fun x => Q b (K x))) u v := by
  rw [kernelForm_apply,kernelForm_apply]
  have H (x : X) : β.expect (fun y => K x y*g y)=δ.expect (fun b => v b*Q b (K x)) :=
    (ip_comm β (K x) g).trans (hq _)
  simp only [H]
  rw [show α.expect (fun x => f x*δ.expect (fun b => v b*Q b (K x)))=
      γ.expect (fun c => u c*P c (fun x => δ.expect (fun b => v b*Q b (K x)))) from hp _]
  simp only [lin_expect,mul_comm (v _),lin_right_scale]

end Transport

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def coreLift (u : CoreT (ZMod p)→ℝ) (x : Full p) := u x.1
noncomputable def pairLift (v : PairT (ZMod p)→ℝ) (x : Full p) := (rmass x.1/aNorm p)*v x.2

theorem core_adjoint (u : CoreT (ZMod p)→ℝ) (F : Full p→ℝ) :
    ip (fullLaw p) (coreLift u) F=coreLaw.expect (fun C => u C*coreEval C F) := by
  unfold ip coreLift fullLaw
  rw [FiniteLaw.expect_product]
  simp only [FiniteLaw.expect_const_mul,coreEval,LinearMap.coe_mk,AddHom.coe_mk,corePart]

theorem private_adjoint (v : PairT (ZMod p)→ℝ) (hv : pairLaw.expect v=0) (F : Full p→ℝ) :
    ip (fullLaw p) (pairLift v) F=pairLaw.expect (fun b => v b*privateEval b F) := by
  let G (b : PairT (ZMod p)) := coreLaw.expect (fun C => rmass C*F (C,b))/aNorm p
  have ht (b : PairT (ZMod p)) : coreLaw.expect (fun C => pairLift v (C,b)*F (C,b))=v b*G b := by
    rw [coreLaw.expect_congr (fun C => show pairLift v (C,b)*F (C,b)=(v b/aNorm p)*(rmass C*F (C,b)) from by unfold pairLift; ring),FiniteLaw.expect_const_mul]
    unfold G; ring
  change ((coreLaw (F:=ZMod p)).product pairLaw).expect (fun x => pairLift v x*F x)=
    pairLaw.expect (fun b => v b*(G b-pairLaw.expect G))
  rw [FiniteLaw.expect_product,Cuts.expect_comm]
  simp only [ht,mul_sub,FiniteLaw.expect_sub,FiniteLaw.expect_mul_const,hv,zero_mul,sub_zero]

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
/-- B is invariant when the two physical halves are interchanged. -/
theorem B_symm (x y : Full p) : B x y=B y x := by
  rw [B_gram,B_gram]; congr 1; apply FiniteLaw.expect_congr; intro z
  simp only [Fintype.sum_prod_type]
  congr 1 <;> rw [sum_comm] <;> exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => mul_comm _ _))

theorem form_B_symm (f g : Full p→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) B f g=kernelForm (fullLaw p) (fullLaw p) B g f := by
  simp only [kernelForm_apply,←FiniteLaw.expect_const_mul]
  rw [Cuts.expect_comm]
  exact FiniteLaw.expect_congr _ fun _ => FiniteLaw.expect_congr _ fun _ => by rw [B_symm]; ring

theorem lift_norm (ha : aNorm p≠0) (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) (hv : pairLaw.expect v=0) :
    nrm (fullLaw p) (coreLift u+pairLift v)^2=nrm coreLaw u^2+nrm pairLaw v^2 := by
  simp only [nrm_sq_expect,fullLaw,FiniteLaw.expect_product,Pi.add_apply,coreLift,pairLift]
  have e (C : CoreT (ZMod p)) (b : PairT (ZMod p)) :
      (u C+rmass C/aNorm p*v b)^2=u C^2+(2*u C*(rmass C/aNorm p))*v b+(rmass C^2/aNorm p^2)*v b^2 := by ring
  simp_rw [e]
  simp only [FiniteLaw.expect_add,FiniteLaw.expect_const,FiniteLaw.expect_const_mul,hv,mul_zero,add_zero,
    div_eq_mul_inv,FiniteLaw.expect_mul_const]
  have hs : coreLaw.expect (fun C : CoreT (ZMod p) => rmass C^2)=aNorm p^2 := (nrm_sq_expect _ _).symm
  rw [hs,mul_inv_cancel₀ (pow_ne_zero _ ha),one_mul]

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
