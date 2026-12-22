module

public import Supplement.SelectedMiddleCollisionPaley
public import Sarkozy.SignedDecompCrude.Removed

/-! The discrete tensor and permutation estimates for the single-pin free Paley kernels. -/

@[expose] public section

namespace Sarkozy.RecordInduction.VerifiedFold

open Finset Sarkozy.PrimeGram

/-- Squared unnormalized Euclidean norm bound for a discrete kernel. -/
def squareKernelBound {α : Type} [Fintype α] (K : α → α → ℝ) (c : ℝ) : Prop :=
  ∀ f : α → ℝ, ∑ x, (∑ y, K x y * f y)^2 ≤ c^2 * ∑ y, (f y)^2

/-- Tensor products of kernels on independent coordinates multiply their Euclidean norm bounds. -/
theorem squareKernelBound_tensor {α β : Type} [Fintype α] [Fintype β]
    {K : α → α → ℝ} {L : β → β → ℝ} {c d : ℝ}
    (hK : squareKernelBound K c) (hL : squareKernelBound L d) :
    squareKernelBound (fun x y : α × β => K x.1 y.1 * L x.2 y.2) (c*d) := by
  intro f
  let H (a : α) (b : β) := ∑ t, L b t * f (a,t)
  have e (a : α) (b : β) :
      (∑ y : α × β, (K a y.1 * L b y.2) * f y) = ∑ s, K a s * H s b := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun s _ => by
      dsimp [H]; rw [mul_sum]
      exact sum_congr rfl fun t _ => by ring
  simp only [Fintype.sum_prod_type,e]
  rw [sum_comm]
  calc _ ≤ ∑ b, c^2 * ∑ s, (H s b)^2 := sum_le_sum fun b _ => hK (fun s => H s b)
       _ = c^2 * ∑ s, ∑ b, (H s b)^2 := by rw [←mul_sum,sum_comm]
       _ ≤ c^2 * ∑ s, d^2 * ∑ t, f (s,t)^2 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => hL (fun t => f (s,t))) (sq_nonneg _)
       _ = _ := by rw [←mul_sum]; ring

/-- Unnormalized bilinear norm bound on physical triples. -/
def rawFormBound {α : Type} [Fintype α] (K : α → α → ℝ) (c : ℝ) : Prop :=
  ∀ f g : α → ℝ, |∑ x, ∑ y, f x * K x y * g y| ≤
      c * (√(∑ x, f x^2) * √(∑ y, g y^2))

theorem squareKernelBound_form {α : Type} [Fintype α] {K : α → α → ℝ} {c : ℝ}
    (h : squareKernelBound K c) (hc : 0 ≤ c) : rawFormBound K c := by
  intro f g
  let H x := ∑ y, K x y * g y
  have e : (∑ x, ∑ y, f x * K x y * g y) = ∑ x, f x * H x := by
    refine sum_congr rfl fun x _ => ?_
    dsimp [H]; rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring
  rw [e]
  have hs := sum_mul_sq_le_sq_mul_sq univ f H
  have hf : 0 ≤ ∑ x, f x^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hh := (Real.abs_le_sqrt hs).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h g) hf))
  rw [Real.sqrt_mul hf,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc] at hh
  exact hh.trans (le_of_eq (by ring))

theorem rawFormBound_reindex {α β : Type} [Fintype α] [Fintype β]
    (ex ey : α ≃ β) {K : β → β → ℝ} {c : ℝ} (h : rawFormBound K c) :
    rawFormBound (fun x y : α => K (ex x) (ey y)) c := by
  intro f g
  have hh := h (fun x => f (ex.symm x)) (fun y => g (ey.symm y))
  have e : (∑ x, ∑ y, f x * K (ex x) (ey y) * g y) =
      ∑ x, ∑ y, f (ex.symm x) * K x y * g (ey.symm y) := by
    apply Fintype.sum_equiv ex
    intro x
    apply Fintype.sum_equiv ey
    intro y; simp
  rw [e]
  have hf := Equiv.sum_comp ex.symm (fun x => (f x)^2)
  have hg := Equiv.sum_comp ey.symm (fun y => (g y)^2)
  rwa [hf,hg] at hh

/-- Addition and one-sided bounded multipliers preserve bilinear norm estimates. -/
theorem rawFormBound_add {α : Type} [Fintype α] {K L : α → α → ℝ} {c d : ℝ}
    (hK : rawFormBound K c) (hL : rawFormBound L d) :
    rawFormBound (fun x y => K x y + L x y) (c+d) := by
  intro f g
  simp only [mul_add,add_mul,sum_add_distrib]
  exact (abs_add_le _ _).trans ((add_le_add (hK f g) (hL f g)).trans (le_of_eq (by ring)))

private theorem factor_length {α : Type} [Fintype α] (d : ℝ) (hd : 0 ≤ d) (a f : α → ℝ)
    (ha : ∀ x, |a x| ≤ d) :
    √(∑ x, (a x * f x)^2) ≤ d * √(∑ x, f x^2) := by
  rw [←Real.sqrt_sq hd,←Real.sqrt_mul (sq_nonneg d)]
  apply Real.sqrt_le_sqrt
  rw [mul_sum]
  exact sum_le_sum fun x _ => by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp (ha x)).1 (abs_le.mp (ha x)).2) (sq_nonneg _)

theorem rawFormBound_left {α : Type} [Fintype α] {K : α → α → ℝ} {c d : ℝ}
    (hK : rawFormBound K c) (hc : 0 ≤ c) (hd : 0 ≤ d) (a : α → ℝ) (ha : ∀ x, |a x| ≤ d) :
    rawFormBound (fun x y => a x * K x y) (d*c) := by
  intro f g
  have hh := hK (fun x => a x * f x) g
  have e : (∑ x, ∑ y, f x * (a x * K x y) * g y) = ∑ x, ∑ y, (a x*f x)*K x y*g y :=
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e]
  refine hh.trans ?_
  calc _ ≤ c * ((d * √(∑ x, f x^2)) * √(∑ y, g y^2)) := by
            gcongr; exact factor_length d hd a f ha
       _ = _ := by ring

theorem rawFormBound_right {α : Type} [Fintype α] {K : α → α → ℝ} {c d : ℝ}
    (hK : rawFormBound K c) (hc : 0 ≤ c) (hd : 0 ≤ d) (a : α → ℝ) (ha : ∀ x, |a x| ≤ d) :
    rawFormBound (fun x y => a y * K x y) (d*c) := by
  intro f g
  have hh := hK f (fun y => a y * g y)
  have e : (∑ x, ∑ y, f x * (a y * K x y) * g y) = ∑ x, ∑ y, f x*K x y*(a y*g y) :=
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e]
  refine hh.trans ?_
  calc _ ≤ c * (√(∑ x, f x^2) * (d * √(∑ y, g y^2))) := by
            gcongr; exact factor_length d hd a g ha
       _ = _ := by ring

end Sarkozy.RecordInduction.VerifiedFold
