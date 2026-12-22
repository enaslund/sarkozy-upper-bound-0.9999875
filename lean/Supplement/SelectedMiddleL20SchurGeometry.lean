module

public import Supplement.SelectedMiddleL20ProtectedBound

/-! Orthogonal coordinates for the three subspaces of the physical Schur comparison. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur
open Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering
open PrivatePin (Full fullLaw)

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def unitCore (C : CoreT (ZMod p)) := rmass C/aNorm p
noncomputable def coefficient (F : Full p→ℝ) (b : PairT (ZMod p)) :=
  coreLaw.expect (fun C => unitCore C*F (C,b))
noncomputable def t (F : Full p→ℝ) := pairLaw.expect (coefficient F)
noncomputable def u (F : Full p→ℝ) (C : CoreT (ZMod p)) := corePart F C-t F*unitCore C
noncomputable def v (F : Full p→ℝ) (b : PairT (ZMod p)) := coefficient F b-t F
noncomputable def S (F : Full p→ℝ) (x : Full p) := t F*unitCore x.1
noncomputable def P (F : Full p→ℝ) := coreLift (u F)+pairLift (v F)
noncomputable def H (F : Full p→ℝ) := F-(S F+P F)

theorem decompose (F : Full p→ℝ) : F=S F+(P F+H F) := by funext x; simp only [H,Pi.add_apply,Pi.sub_apply]; ring

theorem unit_square (ha : aNorm p≠0) :
    coreLaw.expect (fun C : CoreT (ZMod p) => unitCore C^2)=1 := by
  have hs := (nrm_sq_expect (coreLaw (F:=ZMod p)) rmass).symm
  change _=aNorm p^2 at hs
  simp only [unitCore,div_pow]
  simp only [div_eq_mul_inv,FiniteLaw.expect_mul_const,hs,mul_inv_cancel₀ (pow_ne_zero _ ha)]

theorem mean_v (F : Full p→ℝ) : pairLaw.expect (v F)=0 := expect_center _ _

theorem t_eq (F : Full p→ℝ) : t F=ip coreLaw unitCore (corePart F) := by
  unfold t coefficient ip corePart; rw [Cuts.expect_comm]
  simp only [FiniteLaw.expect_const_mul]

theorem unit_orthogonal (ha : aNorm p≠0) (F : Full p→ℝ) : ip coreLaw unitCore (u F)=0 := by
  have h := unit_square ha
  unfold ip u
  simp only [mul_sub,mul_left_comm (unitCore _) (t F),←sq,FiniteLaw.expect_sub,FiniteLaw.expect_const_mul,h,mul_one]
  rw [t_eq]; exact sub_self _

theorem u_orthogonal (ha : aNorm p≠0) (F : Full p→ℝ) : ip coreLaw rmass (u F)=0 := by
  have ht := unit_orthogonal ha F
  have ee : (rmass : CoreT (ZMod p)→ℝ)=fun C => aNorm p*unitCore C := by
    funext C; unfold unitCore; rw [mul_comm,div_mul_cancel₀ _ ha]
  rw [ee,ip_smul_left,ht,mul_zero]

theorem H_point (F : Full p→ℝ) (C : CoreT (ZMod p)) (b : PairT (ZMod p)) :
    H F (C,b)=F (C,b)-corePart F C-unitCore C*v F b := by
  unfold H S P; change _-(t F*unitCore C+(u F C+unitCore C*v F b))=_
  unfold u; ring

theorem corePart_H (F : Full p→ℝ) (C : CoreT (ZMod p)) : corePart (H F) C=0 := by
  change pairLaw.expect (fun b => H F (C,b))=_
  simp only [H_point,FiniteLaw.expect_sub,FiniteLaw.expect_const,FiniteLaw.expect_const_mul,mean_v,mul_zero,sub_zero]
  exact sub_self _

theorem coefficient_H (ha : aNorm p≠0) (F : Full p→ℝ) (b : PairT (ZMod p)) : coefficient (H F) b=0 := by
  unfold coefficient
  have e (C : CoreT (ZMod p)) : unitCore C*H F (C,b)=unitCore C*F (C,b)-unitCore C*corePart F C-unitCore C^2*v F b := by rw [H_point]; ring
  rw [coreLaw.expect_congr e,FiniteLaw.expect_sub,FiniteLaw.expect_sub,FiniteLaw.expect_mul_const,unit_square ha,one_mul]
  change coefficient F b-ip coreLaw unitCore (corePart F)-v F b=_
  rw [←t_eq]; unfold v; ring

theorem core_H (F : Full p→ℝ) (g : CoreT (ZMod p)→ℝ) : ip (fullLaw p) (coreLift g) (H F)=0 := by
  rw [core_adjoint]
  change coreLaw.expect (fun C => g C*corePart (H F) C)=0
  simp only [corePart_H,mul_zero,FiniteLaw.expect_const]

theorem pair_H (ha : aNorm p≠0) (F : Full p→ℝ) (g : PairT (ZMod p)→ℝ) : ip (fullLaw p) (pairLift g) (H F)=0 := by
  unfold ip fullLaw; rw [FiniteLaw.expect_product,Cuts.expect_comm]
  have e (b : PairT (ZMod p)) (C : CoreT (ZMod p)) : pairLift g (C,b)*H F (C,b)=g b*(unitCore C*H F (C,b)) := by unfold pairLift unitCore; ring
  simp only [e,FiniteLaw.expect_const_mul]
  change pairLaw.expect (fun b => g b*coefficient (H F) b)=0
  simp only [coefficient_H ha,mul_zero,FiniteLaw.expect_const]

theorem ip_P_H (ha : aNorm p≠0) (F : Full p→ℝ) : ip (fullLaw p) (P F) (H F)=0 := by
  exact (ip_add_left _ _ _ _).trans (by rw [core_H,pair_H ha,zero_add])

theorem ip_S_PH (ha : aNorm p≠0) (F : Full p→ℝ) : ip (fullLaw p) (S F) (P F+H F)=0 := by
  have eS : S F=(fun x => t F*coreLift unitCore x) := rfl
  rw [eS,ip_smul_left,ip_comm]
  rw [show ip (fullLaw p) (P F+H F) (coreLift unitCore)=_ from ip_add_left _ _ _ _,ip_comm _ (H F),core_H,add_zero,ip_comm]
  rw [core_adjoint]
  change t F*coreLaw.expect (fun C => unitCore C*pairLaw.expect (fun b => u F C+unitCore C*v F b))=0
  simp only [FiniteLaw.expect_add,FiniteLaw.expect_const,FiniteLaw.expect_const_mul,mean_v,mul_zero,add_zero]
  rw [show coreLaw.expect (fun C => unitCore C*u F C)=0 from unit_orthogonal ha F,mul_zero]

private theorem orth_sq {X : Type*} [Fintype X] (μ : FiniteLaw X) (f g : X→ℝ) (h : ip μ f g=0) :
    nrm μ (f+g)^2=nrm μ f^2+nrm μ g^2 := by
  rw [nrm_sq_eq,nrm_sq_eq,nrm_sq_eq]
  change ip μ (fun x => f x+g x) (fun x => f x+g x)=_
  rw [ip_add_left,ip_comm μ f,ip_add_left,ip_comm μ g f,h,add_zero,ip_comm μ g,ip_add_left,h,zero_add]

theorem norm_PH (ha : aNorm p≠0) (F : Full p→ℝ) :
    nrm (fullLaw p) (P F+H F)^2=nrm (fullLaw p) (P F)^2+nrm (fullLaw p) (H F)^2 :=
  orth_sq _ _ _ (ip_P_H ha F)

theorem norm_S_PH (ha : aNorm p≠0) (F : Full p→ℝ) :
    nrm (fullLaw p) F^2=nrm (fullLaw p) (S F)^2+nrm (fullLaw p) (P F+H F)^2 := by
  calc _ = nrm (fullLaw p) (S F+(P F+H F))^2 := congrArg (fun f => nrm (fullLaw p) f^2) (decompose F)
       _ = _ := orth_sq _ _ _ (ip_S_PH ha F)

theorem norm_S (ha : aNorm p≠0) (F : Full p→ℝ) : nrm (fullLaw p) (S F)^2=t F^2 := by
  rw [nrm_sq_expect,fullLaw,FiniteLaw.expect_product]
  simp only [S,mul_pow,FiniteLaw.expect_const,FiniteLaw.expect_const_mul,unit_square ha,mul_one]

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur
