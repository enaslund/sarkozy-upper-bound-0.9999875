module

public import Supplement.SelectedMiddleL20SchurRectangle

/-! Physical diagonal bounds and perturbation terms for the two scalar Schur steps. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur
open Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering
open PrivatePin (Full fullLaw)

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

def RectangleBound (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] (c : ℝ) : Prop :=
  ∀ g : PairT (ZMod p)→ℝ,nrm coreLaw (recOp pairLaw Rc g)≤c*nrm pairLaw g

theorem soft_lower (h3 : p%4=3) (hp : 1024≤p) (w : Target.Weil) {c : ℝ} (hc : 0≤c)
    (hRc : RectangleBound p c) (F : Full p→ℝ) :
    aMinus p^2*nrm (fullLaw p) (S F)^2-aNorm p*c*nrm (fullLaw p) (P F)^2-c^2*nrm (fullLaw p) (H F)^2≤
      kernelForm (fullLaw p) (fullLaw p) Ksoft F F := by
  let ν := fullLaw p
  have ha := aNorm_lower h3 hp w
  have hσ := (aMinus_pos hp).trans_le ha
  have NN := lift_norm hσ.ne' (u F) (v F) (mean_v F)
  change nrm ν (P F)^2=_ at NN
  have hT := nrm_swapOp_le coreLaw pairLaw (Rc (F:=ZMod p)) hc hRc (H F)
  have hR := (abs_ip_le ν (H F) (swapOp coreLaw pairLaw Rc (H F))).trans (mul_le_mul_of_nonneg_left hT (nrm_nonneg _ _))
  have he : kernelForm ν ν centeredSwap (H F) (H F)=ip ν (H F) (swapOp coreLaw pairLaw Rc (H F)) := kernelForm_apply _ _ _ _ _
  rw [←he] at hR
  change abs (kernelForm ν ν centeredSwap (H F) (H F))≤nrm ν (H F)*(c^2*nrm ν (H F)) at hR
  have hC := (abs_ip_le coreLaw (u F) (recOp pairLaw Rc (v F))).trans
    (mul_le_mul_of_nonneg_left (hRc (v F)) (nrm_nonneg _ _))
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (aMinus_pos hp).le ha 2) (sq_nonneg (t F))
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hC).1 (by positivity : 0≤2*aNorm p)
  have h3' := mul_nonneg (mul_nonneg hσ.le hc) (sq_nonneg (nrm coreLaw (u F)-nrm pairLaw (v F)))
  rw [soft_form hσ.ne' h3,norm_S hσ.ne']
  change _-aNorm p*c*nrm ν (P F)^2-c^2*nrm ν (H F)^2≤_+_+kernelForm ν ν centeredSwap (H F) (H F)
  rw [NN]
  nlinarith only [h1,h2,h3',(abs_le.mp hR).1]

theorem pins_upper (h3 : p%4=3) (hp : 1024≤p) (w : Target.Weil) (ao : Target.AhlgrenOno) (F : Full p→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) B F F≤
      (bPrice p*nrm (fullLaw p) (S F)^2+2*bPrice p*nrm (fullLaw p) (S F)*nrm (fullLaw p) (P F+H F))+
      (alpha p*nrm (fullLaw p) (P F)^2+2*bPrice p*nrm (fullLaw p) (P F)*nrm (fullLaw p) (H F)+bPrice p*nrm (fullLaw p) (H F)^2) := by
  let ν := fullLaw p
  let BM := kernelForm ν ν B
  have hσ := (aMinus_pos hp).trans_le (aNorm_lower h3 hp w)
  have hP := protected_bound h3 hp w ao (u F) (v F) (u_orthogonal hσ.ne' F) (mean_v F)
  change BM (P F) (P F)≤alpha p*nrm ν (P F)^2 at hP
  have nB (x y : Full p→ℝ) : BM x y≤bPrice p*nrm ν x*nrm ν y := (le_abs_self _).trans (norm_B h3 w x y)
  have e (x y : Full p→ℝ) : BM (x+y) (x+y)=BM x x+2*BM x y+BM y y := by
    have sym : BM y x=BM x y := form_B_symm y x
    simp only [map_add,LinearMap.add_apply,sym]; ring
  calc
    _ = BM (S F+(P F+H F)) (S F+(P F+H F)) := congrArg (fun f => BM f f) (decompose F)
    _ = (BM (S F) (S F)+2*BM (S F) (P F+H F))+(BM (P F) (P F)+2*BM (P F) (H F)+BM (H F) (H F)) := by rw [e,e (P F)]
    _ ≤ _ := by nlinarith only [hP,nB (S F) (S F),nB (S F) (P F+H F),nB (P F) (H F),nB (H F) (H F)]

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur
