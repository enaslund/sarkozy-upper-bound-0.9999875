module

public import Sarkozy.Cuts.Tilt
public import Sarkozy.Cuts.Envelope
public import Sarkozy.Cuts.Swapped
public import Mathlib.Algebra.QuadraticDiscriminant

/-! The variance of the probability row of a symmetric finite kernel from its
upper and lower quadratic-form bounds. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Sarkozy.Cuts Sarkozy.Recentering

/-- A mean-one row of a kernel with spectrum in `[-a,1+b]` has variance at
most `(1+a)b`. The test functions are the centered row plus a constant. -/
theorem rowVariance_of_spectral_interval {X : Type*} [Fintype X] (μ : FiniteLaw X)
    (K : X → X → ℝ) (hs : ∀ x y,K y x = K x y) (hm : μ.expect (rowFun μ K) = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ f,-a * nrm μ f ^ 2 ≤ kernelForm μ μ K f f ∧
      kernelForm μ μ K f f ≤ (1+b) * nrm μ f ^ 2) :
    μ.expect (fun x => (rowFun μ K x - 1)^2) ≤ (1+a)*b := by
  let r := fun x => rowFun μ K x - 1
  let v := μ.expect (fun x => r x ^ 2)
  let d := kernelForm μ μ K r r
  let e : X → ℝ := fun _ => 1
  have hr : μ.expect r = 0 := by dsimp only [r]; rw [FiniteLaw.expect_sub,hm,FiniteLaw.expect_const,sub_self]
  have hv : 0 ≤ v := μ.expect_nonneg fun x => sq_nonneg (r x)
  have hee : kernelForm μ μ K e e = 1 := by rw [kernelForm_one_right,ip_one_left]; exact hm
  have hre : kernelForm μ μ K r e = v := by
    rw [kernelForm_one_right]
    change μ.expect (fun x => r x * rowFun μ K x) = v
    calc _ = μ.expect (fun x => r x^2+r x) := μ.expect_congr fun x => by dsimp only [r]; ring
         _ = _ := by rw [FiniteLaw.expect_add,hr,add_zero]
  have her : kernelForm μ μ K e r = v := (kernelForm_symm μ K hs e r).trans hre
  have eval (t : ℝ) : kernelForm μ μ K (r+t • e) (r+t • e) = d+2*t*v+t^2 := by
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hee,hre,her,d]
    ring
  have norm (t : ℝ) : nrm μ (r+t • e)^2=v+t^2 := by
    rw [nrm_sq_expect]
    calc _ = μ.expect (fun x => r x^2 + (2*t)*r x + t^2) := μ.expect_congr fun x => by
               simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,e,mul_one]; ring
         _ = _ := by rw [FiniteLaw.expect_add,FiniteLaw.expect_add,FiniteLaw.expect_const_mul,hr,
                           FiniteLaw.expect_const,mul_zero,add_zero]
  have bounds (t : ℝ) := h (r+t • e)
  have low : discrim (1+a) (2*v) (d+a*v) ≤ 0 := by
    apply discrim_le_zero; intro t
    have H := (bounds t).1; rw [eval,norm] at H; linarith only [H]
  have high : discrim b (-(2*v)) ((1+b)*v-d) ≤ 0 := by
    apply discrim_le_zero; intro t
    have H := (bounds t).2; rw [eval,norm] at H; linarith only [H]
  unfold discrim at low high
  change v ≤ (1+a)*b
  rcases hv.eq_or_lt with hz | hv'
  · rw [←hz]; positivity
  · apply le_of_mul_le_mul_right (a:=v*(1+a+b)) _ (mul_pos hv' (by positivity))
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hb low,
      mul_nonpos_of_nonneg_of_nonpos (show 0≤1+a by positivity) high]

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
