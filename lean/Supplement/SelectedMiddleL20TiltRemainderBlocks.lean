module

public import Supplement.SelectedMiddleL20TiltCenteredInteraction

/-! The unweighted rectangle preserves the protected space and costs only
the square of its centered singular value on the orthogonal remainder. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PositiveRoots
open Protected.PrivatePin (fullLaw)
open Protected.Features Protected.Features.Schur WeightedRectangle

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem rectangle_simple_action (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) (x : Full p) :
    recOp (fullLaw p) Ksoft (simple u v) x=recOp pairLaw Rk v x.1*recAdj coreLaw Rk u x.2 := by
  change (coreLaw.product pairLaw).expect _=_
  rw [FiniteLaw.expect_product]
  have e (D : CoreT (ZMod p)) (b : PairT (ZMod p)) : Ksoft x (D,b)*simple u v (D,b)=
      (Rk x.1 b*v b)*(Rk D x.2*u D) := by unfold Ksoft simple;ring
  simp only [e,FiniteLaw.expect_mul_const,FiniteLaw.expect_const_mul]
  rfl

theorem rectangle_P_H (ha : aNorm p≠0) (h3 : p%4=3) (F G : Full p→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) Ksoft (H G) (P F)=0 := by
  let ν := fullLaw p
  let u := Schur.u F
  let v := Schur.v F
  let a := aNorm p
  let A := kernelForm ν ν Ksoft
  have x : recOp ν Ksoft (coreLift u)=fun x=>a*pairLift (recAdj coreLaw Rk u) x := by
    funext x;rw [PairSquare.core_lift_eq,rectangle_simple_action,rec_one];unfold pairLift;change _=a*((rmass x.1/a)*_);field_simp [show a≠0 from ha]
  have y : recOp ν Ksoft (pairLift v)=fun x=>a*coreLift (recOp pairLaw Rk v) x := by
    funext x;rw [PairSquare.pair_lift_eq,rectangle_simple_action,adj_unit h3 ha];unfold coreLift;ring
  have ex : A (H G) (coreLift u)=ip ν (H G) (recOp ν Ksoft (coreLift u)) := kernelForm_apply _ _ _ _ _
  have ey : A (H G) (pairLift v)=ip ν (H G) (recOp ν Ksoft (pairLift v)) := kernelForm_apply _ _ _ _ _
  change A (H G) (coreLift u+pairLift v)=0
  rw [map_add,ex,ey,x,y,ip_comm ν (H G),ip_smul_left,pair_H ha,ip_comm ν (H G),ip_smul_left,core_H]
  ring

theorem rectangle_H_H (h3 : p%4=3) (hp : 2^24≤p) (w : Target.Weil) (four : Target.FourCycle)
    (F G : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) Ksoft (H F) (H G)| ≤
      rectPrice p^2*nrm (fullLaw p) (H F)*nrm (fullLaw p) (H G) := by
  let ν := fullLaw p
  let c := rectPrice p
  have E := core_centered F G (fun _ _=>1)
  simp only [mul_one] at E
  rw [E]
  have form : kernelForm ν ν centeredSwap (H F) (H G)=ip ν (H F) (swapOp coreLaw pairLaw Rc (H G)) :=
    kernelForm_apply _ _ _ _ _
  rw [form]
  have b := nrm_swapOp_le coreLaw pairLaw (Rc (F:=ZMod p)) (show 0≤c from Real.sqrt_nonneg _) (rectangle_bound hp h3 w four) (H G)
  change nrm ν (swapOp coreLaw pairLaw Rc (H G))≤c^2*nrm ν (H G) at b
  change |ip ν (H F) (swapOp coreLaw pairLaw Rc (H G))|≤c^2*nrm ν (H F)*nrm ν (H G)
  exact (abs_ip_le _ _ _).trans ((mul_le_mul_of_nonneg_left b (nrm_nonneg ν (H F))).trans_eq (by ring))

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
