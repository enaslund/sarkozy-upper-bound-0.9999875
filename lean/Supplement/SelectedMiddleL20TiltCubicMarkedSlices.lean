module

public import Supplement.SelectedMiddleL20TiltCubicOldVerified

/-! Bounds for a swapped rectangle with a mark on its two core coordinates.
Ordinary pairs use the operator norm; rare exact pairs use the pointwise bound
and their two-label probability. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
open Sarkozy.Cuts Sarkozy.Recentering
section Abstract
variable {A B : Type*} [Fintype A] [Fintype B]

theorem marked_slice (α : FiniteLaw A) (β : FiniteLaw B) (R : A→B→ℝ) (S : A→ℝ)
    (M : A→Prop) [DecidablePred M] {k C l e θ : ℝ}
    (C0 : 0≤C) (l0 : 0≤l) (e0 : 0≤e)
    (small : ∀ f, nrm α (recOp β R f) ≤ k*nrm β f)
    (bounded : ∀ a b, |R a b|≤C) (mark : ∀ a, |S a|≤l+e*(if M a then 1 else 0))
    (rare : α.expect (fun a => if M a then 1 else 0)≤θ) (f : B→ℝ) :
    α.expect (fun a=>|S a| *(recOp β R f a)^2) ≤ (l*k^2+e*θ*C^2)*nrm β f^2 := by
  let V := nrm β f
  let T := recOp β R f
  have v0 : 0≤V := nrm_nonneg _ _
  have point (a) : |T a|≤C*V := by
    have row : nrm β (R a)≤C := by
      apply le_of_sq_le_sq _ C0
      rw [nrm_sq_expect,←β.expect_const (C^2)]
      exact β.expect_mono (fun b=>by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bounded a b) 2)
    exact (abs_ip_le β (R a) f).trans (mul_le_mul_of_nonneg_right row v0)
  let I := fun a=>if M a then (1:ℝ) else 0
  have elt (a) : |S a| *T a^2≤l*T a^2+ (e*(C*V)^2)*I a := by
    have z := mul_le_mul_of_nonneg_right (mark a) (sq_nonneg (T a))
    have q := pow_le_pow_left₀ (abs_nonneg _) (point a) 2
    rw [sq_abs] at q
    have i0 : 0≤I a := by dsimp [I]; split <;> norm_num
    change _≤(l+e*I a)*T a^2 at z
    linarith only [z,mul_le_mul_of_nonneg_left q (mul_nonneg e0 i0)]
  have total := α.expect_mono elt
  rw [FiniteLaw.expect_add,FiniteLaw.expect_const_mul,FiniteLaw.expect_const_mul,←nrm_sq_expect] at total
  have sq := pow_le_pow_left₀ (nrm_nonneg _ _) (small f) 2
  change nrm α T^2≤(k*V)^2 at sq
  change α.expect I≤θ at rare
  change α.expect (fun a=>|S a| *T a^2)≤(l*k^2+e*θ*C^2)*V^2
  linarith only [total,mul_le_mul_of_nonneg_left sq l0,mul_le_mul_of_nonneg_left rare (mul_nonneg e0 (sq_nonneg (C*V)))]

theorem marked_rows (α : FiniteLaw A) (β : FiniteLaw B) (R : A→B→ℝ) (S : A→A→ℝ) {c : ℝ}
    (row : ∀ x f, α.expect (fun y=>|S x y| *(recOp β R f y)^2)≤c*nrm β f^2)
    (col : ∀ x f, α.expect (fun y=>|S y x| *(recOp β R f y)^2)≤c*nrm β f^2)
    (F : A×B→ℝ) :
    |kernelForm (α.product β) (α.product β) (fun x y=>R x.1 y.2*R y.1 x.2*S x.1 y.1) F F|≤
      c*nrm (α.product β) F^2 := by
  let f := fun a b=>F (a,b)
  let T := fun a b=>recOp β R (f a) b
  let V := fun a=>nrm β (f a)
  have term (a b) : 2*|S a b*T a b*T b a|≤|S a b| *(T a b)^2+|S a b| *(T b a)^2 := by
    rw [abs_mul,abs_mul]
    have z : 2*|T a b| * |T b a|≤(T a b)^2+(T b a)^2 := by
      nlinarith only [sq_nonneg (|T a b|-|T b a|),sq_abs (T a b),sq_abs (T b a)]
    linarith only [mul_le_mul_of_nonneg_left z (abs_nonneg (S a b))]
  have energy : α.expect (fun a=>V a^2)=nrm (α.product β) F^2 := by
    simp only [V,nrm_sq_expect,FiniteLaw.expect_product,f]
  have left := α.expect_mono (fun a=>row a (f a))
  have right := α.expect_mono (fun a=>col a (f a))
  change α.expect (fun a=>α.expect (fun b=>|S a b| *(T a b)^2)) ≤ α.expect (fun a=>c*V a^2) at left
  change α.expect (fun b=>α.expect (fun a=>|S a b| *(T b a)^2)) ≤ α.expect (fun b=>c*V b^2) at right
  rw [Cuts.expect_comm] at right
  rw [FiniteLaw.expect_const_mul,energy] at left right
  have total := α.expect_mono (fun a=>α.expect_mono (term a))
  simp only [FiniteLaw.expect_const_mul,FiniteLaw.expect_add] at total
  rw [core_rows]
  change |α.expect (fun a=>α.expect (fun b=>S a b*T a b*T b a))|≤_
  have ab := (α.abs_expect_le _).trans (α.expect_mono (fun a=>α.abs_expect_le (fun b=>S a b*T a b*T b a)))
  linarith only [total,left,right,ab]

end Abstract
end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
