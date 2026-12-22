module

public import Supplement.SelectedMiddleL20TiltPairMeans

/-! Exact product identities for the three-block decomposition. A score on
the core coordinates leaves the private rectangle maps separable, while a
score on the private coordinates leaves the two adjoints separable. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.WeightedRectangle
open Sarkozy.Cuts Sarkozy.Recentering

variable {A B : Type*} [Fintype A] [Fintype B]

def simple (f : A→ℝ) (g : B→ℝ) (x : A×B) := f x.1*g x.2

theorem core_factor (α : FiniteLaw A) (β : FiniteLaw B) (R : A→B→ℝ) (K : A→A→ℝ)
    (f h : A→ℝ) (g k : B→ℝ) :
    kernelForm (α.product β) (α.product β) (fun x y => R x.1 y.2*R y.1 x.2*K x.1 y.1)
      (simple f g) (simple h k) =
    α.expect (fun C => α.expect (fun D => (f C*h D*K C D)*(recOp β R k C*recOp β R g D))) := by
  rw [kernelForm_apply,FiniteLaw.expect_product]
  apply α.expect_congr
  intro C
  simp only [simple,FiniteLaw.expect_product,←FiniteLaw.expect_const_mul,recOp]
  rw [expect_comm β α]
  apply α.expect_congr
  intro D
  apply β.expect_congr
  intro b
  simp only [←FiniteLaw.expect_const_mul,←FiniteLaw.expect_mul_const]
  apply β.expect_congr
  intro e
  ring

theorem private_factor (α : FiniteLaw A) (β : FiniteLaw B) (R : A→B→ℝ) (K : B→B→ℝ)
    (f h : A→ℝ) (g k : B→ℝ) :
    kernelForm (α.product β) (α.product β) (fun x y => R x.1 y.2*R y.1 x.2*K x.2 y.2)
      (simple f g) (simple h k) =
    β.expect (fun b => β.expect (fun e => (g b*k e*K b e)*(recAdj α R h b*recAdj α R f e))) := by
  rw [kernelForm_apply,FiniteLaw.expect_product,expect_comm α β]
  apply β.expect_congr
  intro b
  simp only [simple,FiniteLaw.expect_product,←FiniteLaw.expect_const_mul,recAdj]
  rw [show (fun C => α.expect (fun D => β.expect (fun e =>
    f C*g b*(R C e*R D b*K b e*(h D*k e))))) = (fun C => β.expect (fun e => α.expect (fun D =>
    f C*g b*(R C e*R D b*K b e*(h D*k e))))) from funext (fun _ => expect_comm _ _ _)]
  rw [expect_comm α β]
  apply β.expect_congr
  intro e
  simp only [←FiniteLaw.expect_const_mul,←FiniteLaw.expect_mul_const]
  apply α.expect_congr; intro D
  apply α.expect_congr; intro C
  ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.WeightedRectangle
