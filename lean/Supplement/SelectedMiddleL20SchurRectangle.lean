module

public import Supplement.SelectedMiddleL20SchurGeometry

/-! Expand the swapped soft rectangle around its physical mass vector. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur
open Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering
open PrivatePin (Full fullLaw)
variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

private theorem a_eq (ha : aNorm p≠0) (C : CoreT (ZMod p)) : rmass C=aNorm p*unitCore C := by
  unfold unitCore; rw [mul_comm,div_mul_cancel₀ _ ha]

theorem adj_unit_zero (h3 : p%4=3) (b : PairT (ZMod p)) : recAdj coreLaw Rc unitCore b=0 := by
  have e (C : CoreT (ZMod p)) : Rc C b*unitCore C=(Rk C b*rmass C-rmass C^2)*(aNorm p)⁻¹ := by unfold Rc unitCore; ring
  unfold recAdj; rw [coreLaw.expect_congr e,FiniteLaw.expect_mul_const,FiniteLaw.expect_sub]
  have h := adj_rmass (JointRows.PaleyGauss.chi_neg_one h3) b
  change coreLaw.expect (fun C => Rk C b*rmass C)=_ at h
  rw [h,nrm_sq_expect,sub_self,zero_mul]

noncomputable def centeredSwap (x y : Full p) := Rc x.1 y.2*Rc y.1 x.2
noncomputable def mixed (x y : Full p) := rmass x.1*Rc y.1 x.2

private theorem centered_core (g : CoreT (ZMod p)→ℝ) (x : Full p) :
    recOp (fullLaw p) centeredSwap (coreLift g) x=0 := by
  have e := swapOp_tensor coreLaw pairLaw Rc g (fun _ => 1) x
  rw [recOp_Rc_one,zero_mul] at e
  simpa only [coreLift,mul_one,centeredSwap,fullLaw,recOp,swapOp] using e

private theorem centered_pair (h3 : p%4=3) (g : PairT (ZMod p)→ℝ) (x : Full p) :
    recOp (fullLaw p) centeredSwap (pairLift g) x=0 := by
  have e := swapOp_tensor coreLaw pairLaw Rc (unitCore (p:=p)) g x
  rw [adj_unit_zero h3,mul_zero] at e; exact e

private theorem centered_perp (h3 : p%4=3) (F : Full p→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) centeredSwap F F=
      kernelForm (fullLaw p) (fullLaw p) centeredSwap (H F) (H F) := by
  let Q := kernelForm (fullLaw p) (fullLaw p) centeredSwap
  have sc (f : Full p→ℝ) (g : CoreT (ZMod p)→ℝ) : Q f (coreLift g)=0 := by
    rw [show Q f (coreLift g)=ip (fullLaw p) f (recOp (fullLaw p) centeredSwap (coreLift g)) from kernelForm_apply _ _ _ _ _]
    simp only [ip,centered_core,mul_zero,FiniteLaw.expect_const]
  have sp (f : Full p→ℝ) (g : PairT (ZMod p)→ℝ) : Q f (pairLift g)=0 := by
    rw [show Q f (pairLift g)=ip (fullLaw p) f (recOp (fullLaw p) centeredSwap (pairLift g)) from kernelForm_apply _ _ _ _ _]
    simp only [ip,centered_pair h3,mul_zero,FiniteLaw.expect_const]
  have erase (f : Full p→ℝ) : Q f F=Q f (H F) := by
    calc _ = Q f (S F+(P F+H F)) := congrArg (Q f) (decompose F)
         _ = _ := by
           rw [show S F=coreLift (fun C => t F*unitCore C) from rfl]
           simp only [P,map_add,sc,sp,zero_add]
  have sym := swapKernel_symm coreLaw pairLaw (Rc (F:=ZMod p)) F (H F)
  exact (erase F).trans (sym.trans (erase (H F)))

theorem mixed_form (ha : aNorm p≠0) (h3 : p%4=3) (F : Full p→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) mixed F F=
      aNorm p*ip coreLaw (u F) (recOp pairLaw Rc (v F)) := by
  let μ := coreLaw (F:=ZMod p)
  let β := pairLaw (F:=ZMod p)
  let ν := fullLaw p
  let T := recAdj μ Rc (corePart F)
  have e (x : Full p) : ν.expect (fun y => mixed x y*F y)=rmass x.1*T x.2 := by
    change (μ.product β).expect _=_
    rw [FiniteLaw.expect_product]
    simp only [mixed,mul_assoc,FiniteLaw.expect_const_mul]
    rfl
  have e' (C : CoreT (ZMod p)) (b : PairT (ZMod p)) : F (C,b)*(rmass C*T b)=(aNorm p*T b)*(unitCore C*F (C,b)) := by rw [a_eq ha C]; ring
  have hT : T=recAdj μ Rc (u F) := by
    funext b
    have h (C : CoreT (ZMod p)) : Rc C b*u F C=Rc C b*corePart F C-t F*(Rc C b*unitCore C) := by unfold u; ring
    change μ.expect _=μ.expect _
    rw [μ.expect_congr h,FiniteLaw.expect_sub,FiniteLaw.expect_const_mul]
    rw [show μ.expect (fun C => Rc C b*unitCore C)=0 from adj_unit_zero h3 b,mul_zero,sub_zero]
  have meanT : β.expect T=0 := by
    rw [show β.expect T=ip β T (fun _ => 1) from (ip_comm β _ _).trans (ip_one_left β T) |>.symm]
    rw [ip_recAdj]; simp only [ip,β,recOp_Rc_one,mul_zero,FiniteLaw.expect_const]
  have hform : kernelForm ν ν mixed F F=aNorm p*ip β T (coefficient F) := by
    rw [kernelForm_apply]; simp only [e]; change (μ.product β).expect _=_
    rw [FiniteLaw.expect_product,Cuts.expect_comm]; simp only [e',FiniteLaw.expect_const_mul]
    change β.expect (fun b => aNorm p*T b*coefficient F b)=_
    simp only [mul_assoc,FiniteLaw.expect_const_mul,ip]
  have drop : ip β T (coefficient F)=ip β T (v F) := by
    unfold ip v; simp only [mul_sub,FiniteLaw.expect_sub,FiniteLaw.expect_mul_const,meanT,zero_mul,sub_zero]
  rw [hform,drop,hT,ip_recAdj]

private theorem rank_form (ha : aNorm p≠0) (F : Full p→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) (fun x y => rmass x.1*rmass y.1) F F=aNorm p^2*t F^2 := by
  let ν := fullLaw p
  have h := core_adjoint (rmass (F:=ZMod p)) F
  change ν.expect (fun x => rmass x.1*F x)=coreLaw.expect (fun C => rmass C*corePart F C) at h
  have h2 : ν.expect (fun x => rmass x.1*F x)=aNorm p*t F := by
    rw [h,t_eq]; simp only [a_eq ha,mul_assoc,FiniteLaw.expect_const_mul,ip]
  rw [kernelForm_apply]
  change ν.expect _=_
  simp only [mul_assoc,FiniteLaw.expect_const_mul]
  change ν.expect (fun x => F x*(rmass x.1*ν.expect (fun y => rmass y.1*F y)))=_
  rw [h2]
  have e (x : Full p) : F x*(rmass x.1*(aNorm p*t F))=(rmass x.1*F x)*(aNorm p*t F) := by ring
  rw [ν.expect_congr e,FiniteLaw.expect_mul_const,h2]; ring

theorem soft_form (ha : aNorm p≠0) (h3 : p%4=3) (F : Full p→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) Ksoft F F=aNorm p^2*t F^2+
      2*aNorm p*ip coreLaw (u F) (recOp pairLaw Rc (v F))+
      kernelForm (fullLaw p) (fullLaw p) centeredSwap (H F) (H F) := by
  let ν := fullLaw p
  have es (x y : Full p) : Ksoft x y=rmass x.1*rmass y.1+mixed x y+mixed y x+centeredSwap x y := by
    unfold Ksoft mixed centeredSwap Rc; ring
  have et : kernelForm ν ν (fun x y => mixed y x) F F=kernelForm ν ν mixed F F := by
    simp only [kernelForm_apply,←FiniteLaw.expect_const_mul]; rw [Cuts.expect_comm]
    exact ν.expect_congr fun _ => ν.expect_congr fun _ => by ring
  rw [funext (fun x => funext (es x))]
  dsimp only [ν] at et
  simp only [L20Cap.kernelForm_add_kernel,et,rank_form ha,mixed_form ha h3,centered_perp h3 F]
  ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur
