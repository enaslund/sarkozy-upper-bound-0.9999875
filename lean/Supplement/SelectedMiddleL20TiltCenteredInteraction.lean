module

public import Supplement.SelectedMiddleL20TiltLinearChamber

/-! In the doubly orthogonal chamber, both copies of the accepting rectangle
may be centered exactly in each individual linear-score placement. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PositiveRoots
open Protected.PrivatePin (fullLaw)
open Protected.Features Protected.Features.Schur WeightedRectangle

section Abstract
variable {A B : Type*} [Fintype A] [Fintype B]

theorem core_rows (α : FiniteLaw A) (β : FiniteLaw B) (R : A→B→ℝ) (K : A→A→ℝ) (F G : A×B→ℝ) :
    kernelForm (α.product β) (α.product β) (fun x y=>R x.1 y.2*R y.1 x.2*K x.1 y.1) F G=
      α.expect (fun C=>α.expect (fun D=>K C D*(β.expect (fun b=>R D b*F (C,b)))*
        (β.expect (fun e=>R C e*G (D,e))))) := by
  rw [kernelForm_apply,FiniteLaw.expect_product]
  apply α.expect_congr;intro C
  simp only [FiniteLaw.expect_product,←FiniteLaw.expect_const_mul]
  rw [Cuts.expect_comm β α]
  apply α.expect_congr;intro D
  simp only [←FiniteLaw.expect_mul_const]
  rw [Cuts.expect_comm β β]
  apply β.expect_congr;intro b
  apply β.expect_congr;intro e
  ring

theorem private_cols (α : FiniteLaw A) (β : FiniteLaw B) (R : A→B→ℝ) (K : B→B→ℝ) (F G : A×B→ℝ) :
    kernelForm (α.product β) (α.product β) (fun x y=>R x.1 y.2*R y.1 x.2*K x.2 y.2) F G=
      β.expect (fun b=>β.expect (fun e=>K b e*(α.expect (fun C=>R C e*F (C,b)))*
        (α.expect (fun D=>R D b*G (D,e))))) := by
  rw [kernelForm_prodComm]
  let R' (b : B) (C : A) := R C b
  have eq (x y : B×A) : R x.2 y.1*R y.2 x.1*K x.1 y.1=R' x.1 y.2*R' y.1 x.2*K x.1 y.1 := by unfold R';ring
  simp only [eq]
  exact core_rows β α R' K (fun x=>F (x.2,x.1)) (fun x=>G (x.2,x.1))

end Abstract

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem centered_row (F : Full p→ℝ) (C D : CoreT (ZMod p)) :
    pairLaw.expect (fun b=>Rk C b*H F (D,b))=pairLaw.expect (fun b=>Rc C b*H F (D,b)) := by
  simp only [Rc,sub_mul,FiniteLaw.expect_sub,FiniteLaw.expect_const_mul]
  change _=_-rmass C*corePart (H F) D
  rw [corePart_H,mul_zero,sub_zero]

theorem centered_col (ha : aNorm p≠0) (F : Full p→ℝ) (b e : PairT (ZMod p)) :
    coreLaw.expect (fun C=>Rk C b*H F (C,e))=coreLaw.expect (fun C=>Rc C b*H F (C,e)) := by
  have z : coreLaw.expect (fun C=>rmass C*H F (C,e))=0 := by
    have eq (C : CoreT (ZMod p)) : rmass C*H F (C,e)=aNorm p*(Schur.unitCore C*H F (C,e)) := by
      unfold Schur.unitCore;field_simp
    simp only [eq,FiniteLaw.expect_const_mul]
    change aNorm p*coefficient (H F) e=0
    rw [coefficient_H ha,mul_zero]
  simp only [Rc,sub_mul,FiniteLaw.expect_sub,z,sub_zero]

theorem core_centered (F G : Full p→ℝ) (K : CoreT (ZMod p) → CoreT (ZMod p)→ℝ) :
    let A := kernelForm (fullLaw p) (fullLaw p)
    A (fun x y=>Ksoft x y*K x.1 y.1) (H F) (H G)=A (fun x y=>centeredSwap x y*K x.1 y.1) (H F) (H G) := by
  change kernelForm _ _ (fun x y=>Rk x.1 y.2*Rk y.1 x.2*K x.1 y.1) (H F) (H G)=
      kernelForm _ _ (fun x y=>Rc x.1 y.2*Rc y.1 x.2*K x.1 y.1) (H F) (H G)
  unfold fullLaw
  rw [core_rows,core_rows]
  simp only [centered_row]

theorem private_centered (ha : aNorm p≠0) (F G : Full p→ℝ) (K : PairT (ZMod p)→PairT (ZMod p)→ℝ) :
    let A := kernelForm (fullLaw p) (fullLaw p)
    A (fun x y=>Ksoft x y*K x.2 y.2) (H F) (H G)=A (fun x y=>centeredSwap x y*K x.2 y.2) (H F) (H G) := by
  change kernelForm _ _ (fun x y=>Rk x.1 y.2*Rk y.1 x.2*K x.2 y.2) (H F) (H G)=
      kernelForm _ _ (fun x y=>Rc x.1 y.2*Rc y.1 x.2*K x.2 y.2) (H F) (H G)
  unfold fullLaw
  rw [private_cols,private_cols]
  simp only [centered_col ha]

noncomputable def centeredLinear (x y : Full p) := centeredSwap x y*etaBar score x y

theorem linear_H_H (ha : aNorm p≠0) (F G : Full p→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) linearScore (H F) (H G)=
      kernelForm (fullLaw p) (fullLaw p) centeredLinear (H F) (H G) := by
  let ν := fullLaw p
  let B := kernelForm ν ν
  let α (j : Fin 3) (x y : Full p) := Ksoft x y*score j x y
  let β (j : Fin 3) (x y : Full p) := centeredSwap x y*score j x y
  have eq (j : Fin 3) : B (α j) (H F) (H G)=B (β j) (H F) (H G) := by
    fin_cases j
    · exact core_centered F G (fun C D=>pairScore (CoreFibre.corePair false C).val (CoreFibre.corePair true D).val)
    · exact private_centered ha F G (fun b e=>pairScore b.val e.val)
    · exact core_centered F G (fun C D=>pairScore (CoreFibre.corePair true C).val (CoreFibre.corePair false D).val)
  have lin (R : Full p→Full p→ℝ) : (fun x y=>R x y*etaBar score x y)=
      (fun x y=>(1/3:ℝ)*((R x y*score 0 x y+R x y*score 1 x y)+R x y*score 2 x y)) := by
    funext x y;unfold etaBar;simp only [Fin.sum_univ_three];ring
  unfold linearScore centeredLinear
  rw [lin,lin (R:=centeredSwap)]
  simp only [kernelForm_smul,Layer.kernelForm_add_kernel]
  change _*(B (α 0) (H F) (H G)+B (α 1) (H F) (H G)+B (α 2) (H F) (H G))=
    _*(B (β 0) (H F) (H G)+B (β 1) (H F) (H G)+B (β 2) (H F) (H G))
  simp only [eq]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
