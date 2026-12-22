module

public import Supplement.SelectedMiddleCollisionPins
public import Sarkozy.MiddleRecords.CollisionMatrix

/-! Factorization of the physical no-cross kernel through the published five-by-five
collision matrix and five signed coordinate maps. -/

@[expose] public section

namespace Sarkozy.RecordInduction.VerifiedFold

open Finset Sarkozy.PrimeGram Sarkozy.SignedComponents
open Sarkozy.MiddleRecords (collMat collMat_form_le collMat_norm_sq_le)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Coordinates of the five maps (the last two use the middle coordinate). -/
def featureCoord : Fin 5 → Fin 3 := ![0,1,2,1,1]

/-- Weights of the three ordinary and two signed coordinate maps. -/
noncomputable def featureWeight (x : Fin 3 → F) : Fin 5 → ℝ := ![1,1,1,kSign x,hSign x]

/-- The physical single-pin bundle, expressed in terms of the certified five-by-five matrix. -/
theorem collisionNoCross_matrix (x y : Fin 3 → F) :
    collisionNoCross x y = ∑ a, ∑ b, collMat a b * featureWeight x a * featureWeight y b *
      hitPin x y (featureCoord a) (featureCoord b) := by
  simp [collisionNoCross, Fin.sum_univ_three, Fin.sum_univ_five, noCrossAt,
    collMat, featureWeight, featureCoord]
  ring

/-- A signed coordinate marginal of a physical function, including the uniform half-law weight. -/
noncomputable def pinMarginal (u : (Fin 3 → F) → ℝ) (a : Fin 5) (v : F) : ℝ :=
  Enu (fun x => u x * featureWeight x a * if x (featureCoord a) = v then 1 else 0)

private theorem pinMarginal_sum (u : (Fin 3 → F) → ℝ) (a : Fin 5) :
    ∑ v, pinMarginal u a v = Enu (fun x => u x * featureWeight x a) := by
  unfold pinMarginal Enu
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [←sum_div,←mul_sum, sum_ite_eq,mem_univ,ite_true,mul_one]

private theorem marginals_pin (f g : (Fin 3 → F) → ℝ) (a b : Fin 5) :
    ∑ v, pinMarginal f a v * pinMarginal g b v =
      E2 (fun x y => featureWeight x a * featureWeight y b *
        hitPin x y (featureCoord a) (featureCoord b)) f g := by
  unfold pinMarginal Enu E2
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : x (featureCoord a) = y (featureCoord b)
  · simp [hitPin,h, mul_ite,ite_mul,ite_div,pow_two]
    ring
  · simp [hitPin,h, mul_ite,ite_mul,ite_div]

private theorem E2_finite_sum {ι : Type} [Fintype ι]
    (K : ι → (Fin 3 → F) → (Fin 3 → F) → ℝ) (f g : (Fin 3 → F) → ℝ) :
    E2 (fun x y => ∑ a, K a x y) f g = ∑ a, E2 (K a) f g := by
  unfold E2
  simp only [mul_sum,sum_div]
  conv_lhs => arg 2; ext x; rw [sum_comm]
  exact sum_comm

private theorem E2_scaled (K : (Fin 3 → F) → (Fin 3 → F) → ℝ) (c : ℝ)
    (f g : (Fin 3 → F) → ℝ) : E2 (fun x y => c * K x y) f g = c * E2 K f g := by
  unfold E2
  simp only [mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- The exact physical bilinear form factors through the five signed marginals, with the
same matrix at each field value. -/
theorem collisionNoCross_form (f g : (Fin 3 → F) → ℝ) :
    E2 collisionNoCross f g =
      ∑ v, ∑ a, pinMarginal f a v * ∑ b, collMat a b * pinMarginal g b v := by
  have h : (collisionNoCross (F := F)) = fun x y => ∑ a, ∑ b, collMat a b *
      (featureWeight x a * featureWeight y b * hitPin x y (featureCoord a) (featureCoord b)) := by
    funext x y
    rw [collisionNoCross_matrix]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [h]
  simp_rw [E2_finite_sum,E2_scaled,←marginals_pin,mul_sum]
  conv_lhs => arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- Center each signed coordinate marginal on the uniform field. -/
noncomputable def centeredPinMarginal (u : (Fin 3 → F) → ℝ) (a : Fin 5) (v : F) : ℝ :=
  pinMarginal u a v - (∑ t, pinMarginal u a t) / (Fintype.card F : ℝ)

private theorem marginal_zero {u : (Fin 3 → F) → ℝ} (hu : Enu u = 0) (a : Fin 5)
    (ha : a.val < 3) : ∑ v, pinMarginal u a v = 0 := by
  rw [pinMarginal_sum]
  suffices h : ∀ x : Fin 3 → F, featureWeight x a = 1 by simpa only [h,mul_one] using hu
  intro x
  fin_cases a <;> norm_num at ha
  all_goals rfl

omit [DecidableEq F] in
private theorem center_sum (A B : F → ℝ) :
    ∑ v, (A v - (∑ t, A t)/(Fintype.card F : ℝ)) *
      (B v - (∑ t, B t)/(Fintype.card F : ℝ)) =
      (∑ v, A v * B v) - (∑ v, A v)*(∑ v, B v)/(Fintype.card F : ℝ) := by
  have hF : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [sub_mul,mul_sub,sum_sub_distrib,←sum_mul,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

omit [Field F] [DecidableEq F] in
private theorem order_pins (U V : Fin 5 → F → ℝ) :
    (∑ v, ∑ a, U a v * ∑ b, collMat a b * V b v) =
      ∑ a, ∑ b, collMat a b * ∑ v, U a v * V b v := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun v _ => by ring

/-- The contribution of constant field inputs vanishes after centering both physical functions. -/
theorem collisionNoCross_centered {f g : (Fin 3 → F) → ℝ} (hf : Enu f = 0) (hg : Enu g = 0) :
    E2 collisionNoCross f g = ∑ v, ∑ a, centeredPinMarginal f a v *
      ∑ b, collMat a b * centeredPinMarginal g b v := by
  rw [collisionNoCross_form,order_pins,order_pins]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [centeredPinMarginal,center_sum]
  by_cases ha : a.val < 3
  · simp [marginal_zero hf a ha]
  by_cases hb : b.val < 3
  · simp [marginal_zero hg b hb]
  have hz : collMat a b = 0 := by
    fin_cases a <;> fin_cases b
    all_goals norm_num at ha
    all_goals norm_num at hb
    all_goals rfl
  rw [hz,zero_mul,zero_mul]

/-- The verified five-by-five matrix bound, now applied to the physical centered marginals. -/
theorem collisionNoCross_norm {f g : (Fin 3 → F) → ℝ} (hf : Enu f = 0) (hg : Enu g = 0) :
    |E2 collisionNoCross f g| ≤ (56119 / 10000) *
      (√(∑ v, ∑ a, (centeredPinMarginal f a v)^2) *
       √(∑ v, ∑ a, (centeredPinMarginal g a v)^2)) := by
  rw [collisionNoCross_centered hf hg]
  let U (v : F) (a : Fin 5) := centeredPinMarginal f a v
  let V (v : F) (a : Fin 5) := centeredPinMarginal g a v
  let W (v : F) (a : Fin 5) := ∑ b, collMat a b * V v b
  let c : ℝ := 56119/10000
  change |∑ v, ∑ a, U v a * W v a| ≤ c * (√(∑ v, ∑ a, U v a ^2) * √(∑ v, ∑ a, V v a ^2))
  have hm : (∑ v, ∑ a, W v a ^2) ≤ c^2 * ∑ v, ∑ a, V v a ^2 := by
    rw [mul_sum]
    exact sum_le_sum fun v _ => collMat_norm_sq_le (V v)
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun z : F × Fin 5 => U z.1 z.2)
    (fun z : F × Fin 5 => W z.1 z.2)
  simp only [Fintype.sum_prod_type] at hcs
  have hU : 0 ≤ ∑ v, ∑ a, U v a ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hh := (Real.abs_le_sqrt hcs).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hm hU))
  have hc : 0 ≤ c := by dsimp [c]; norm_num
  rw [Real.sqrt_mul hU,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc] at hh
  exact hh.trans (le_of_eq (by ring))

end Sarkozy.RecordInduction.VerifiedFold
