module

public import Supplement.SelectedMiddleCollisionSynthesis

/-! Separating constant field inputs in the physical five-feature collision form. -/

@[expose] public section

namespace Sarkozy.RecordInduction.VerifiedFold

open Finset Sarkozy.PrimeGram Sarkozy.SignedComponents
open Sarkozy.MiddleRecords (collMat collMat_norm_sq_le gamma5 a5 b5)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)

noncomputable def collisionCenteredForm (f g : (Fin 3 → F) → ℝ) :=
  ∑ v, ∑ a, centeredPinMarginal f a v * ∑ b, collMat a b * centeredPinMarginal g b v

noncomputable def signedMean (f : (Fin 3 → F) → ℝ) :=
  Enu (fun x => f x*kSign x) + Enu (fun x => f x*hSign x)

private noncomputable def totalFeature (f : (Fin 3 → F) → ℝ) : Fin 5 → ℝ :=
  ![Enu f,Enu f,Enu f,Enu (fun x => f x*kSign x),Enu (fun x => f x*hSign x)]

private theorem pin_total (f : (Fin 3 → F) → ℝ) (a : Fin 5) : ∑ v, pinMarginal f a v = totalFeature f a := by
  unfold pinMarginal Enu
  rw [sum_comm]
  calc _ = ∑ x, hfI x * (f x * featureWeight x a) / Hcard (F := F) := by
             refine sum_congr rfl fun x _ => ?_
             simp only [←sum_div,←mul_sum,sum_ite_eq,mem_univ,ite_true,mul_one]
       _ = _ := by fin_cases a <;> simp [totalFeature,featureWeight,Enu]

omit [Field F] [DecidableEq F] in
private theorem matrix_order (U V : Fin 5 → F → ℝ) :
    (∑ v, ∑ a, U a v * ∑ b, collMat a b * V b v) =
      ∑ a, ∑ b, collMat a b * ∑ v, U a v * V b v := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun v _ => by ring

private theorem center_gram (f g : (Fin 3 → F) → ℝ) (a b : Fin 5) :
    ∑ v, centeredPinMarginal f a v * centeredPinMarginal g b v =
      ∑ v, pinMarginal f a v * pinMarginal g b v - totalFeature f a * totalFeature g b / pF := by
  have hp : pF ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [centeredPinMarginal,pin_total,sub_mul,mul_sub,sum_sub_distrib,←sum_mul,←mul_sum,
    sum_const,card_univ,nsmul_eq_mul,pin_total]
  field_simp
  ring

/-- Exact constant-field contribution of the actual physical collision feature matrix. -/
theorem collisionNoCross_mean_decomp (f g : (Fin 3 → F) → ℝ) :
    E2 collisionNoCross f g = collisionCenteredForm f g +
      (15*Enu f*Enu g + Enu f*signedMean g + signedMean f*Enu g)/pF := by
  rw [collisionNoCross_form,collisionCenteredForm,matrix_order,matrix_order]
  simp only [center_gram,mul_sub,sum_sub_distrib]
  have h : (∑ a, ∑ b, collMat a b * (totalFeature f a * totalFeature g b / pF)) =
      (15*Enu f*Enu g + Enu f*signedMean g + signedMean f*Enu g)/pF := by
    simp [Fin.sum_univ_five,collMat,totalFeature,signedMean]
    ring
  rw [h]
  ring

theorem collisionCenteredForm_bound (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (h19 : 19 ≤ Fintype.card F) (f g : (Fin 3 → F) → ℝ) :
    |collisionCenteredForm f g| ≤ ((56119/10000) * (gamma5 (1/pF) (1/√pF) / pF)) *
      (√(Enu (fun x => f x^2)) * √(Enu (fun x => g x^2))) := by
  let U (v : F) (a : Fin 5) := centeredPinMarginal f a v
  let V (v : F) (a : Fin 5) := centeredPinMarginal g a v
  let W (v : F) (a : Fin 5) := ∑ b, collMat a b * V v b
  let c : ℝ := 56119/10000
  let D := gamma5 (1/pF) (1/√pF)/pF
  have hp : (19:ℝ) ≤ pF := by exact_mod_cast h19
  have hq5 : 1/pF ≤ 1/5 := by apply one_div_le_one_div_of_le (by norm_num); linarith
  have h1 : 0 < 1-1/pF := by linarith
  have h2 : 0 < 1-2*(1/pF) := by linarith
  have hD : 0 ≤ D := by dsimp [D,gamma5,a5,b5]; positivity
  have hc : 0 ≤ c := by dsimp [c]; norm_num
  have hW : (∑ v, ∑ a, W v a^2) ≤ c^2 * ∑ v, ∑ a, V v a^2 := by
    rw [mul_sum]; exact sum_le_sum fun v _ => collMat_norm_sq_le (V v)
  have hV := centeredPin_energy hR h3 h19 g
  have hU := centeredPin_energy hR h3 h19 f
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun z : F × Fin 5 => U z.1 z.2) (fun z => W z.1 z.2)
  simp only [Fintype.sum_prod_type] at hcs
  have hU0 : 0 ≤ ∑ v, ∑ a, U v a ^2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hNu : 0 ≤ Enu (fun x => g x ^2) := sum_nonneg fun x _ =>
    div_nonneg (mul_nonneg (hfI_nonneg' x) (sq_nonneg _)) (PrimeGram.Hcard_pos (F := F) hR h19).le
  have hh := Real.abs_le_sqrt (hcs.trans (mul_le_mul hU (hW.trans (mul_le_mul_of_nonneg_left hV
      (sq_nonneg c))) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (hU0.trans hU)))
  change |collisionCenteredForm f g| ≤ √((D*Enu (fun x => f x^2)) * (c^2*(D*Enu (fun x => g x^2)))) at hh
  rw [Real.sqrt_mul (hU0.trans hU),Real.sqrt_mul hD,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc,
    Real.sqrt_mul hD] at hh
  change _ ≤ (c*D)*_
  refine hh.trans (le_of_eq ?_)
  linear_combination c * √(Enu (fun x => f x^2)) * √(Enu (fun x => g x^2)) * Real.mul_self_sqrt hD

/-- An uncentered function contributes at most twice its ν norm through the two half signs. -/
theorem signedMean_bound (hR : ringChar F ≠ 2) (h19 : 19 ≤ Fintype.card F)
    (f : (Fin 3 → F) → ℝ) : |signedMean f| ≤ 2*√(Enu (fun x => f x^2)) := by
  have hH := PrimeGram.Hcard_pos (F := F) hR h19
  have hL := Real.le_sqrt_of_sq_le (sum_hf_abs_sq hR h19 f)
  have h (s : (Fin 3 → F) → ℝ) (hs : ∀ x, |s x| ≤ 1) :
      |Enu (fun x => f x * s x)| ≤ √(Enu (fun x => f x^2)) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => ?_).trans hL)
    rw [abs_div,abs_mul,abs_mul,abs_of_nonneg (hfI_nonneg' x),abs_of_pos hH]
    apply div_le_div_of_nonneg_right _ hH.le
    apply mul_le_mul_of_nonneg_left _ (hfI_nonneg' x)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hs x) (abs_nonneg (f x))
  exact (abs_add_le _ _).trans ((add_le_add (h kSign (fun x => abs_chi_le (F := F) (x 2-x 1)))
    (h hSign (fun x => abs_chi_le (F := F) (x 1-x 0)))).trans (le_of_eq (by ring)))

end Sarkozy.RecordInduction.VerifiedFold
