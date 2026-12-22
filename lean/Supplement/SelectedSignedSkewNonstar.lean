module

public import Supplement.SelectedSignedSkewProjection

/-! The nonstar part of the skew signed-fold difference on one prime. The
orthogonal middle-coordinate projection saves the second copy of its norm. -/
@[expose] public section
namespace Sarkozy.RecordInduction.VerifiedFold.Skew

open Finset Sarkozy.SignedEstimates Sarkozy.MiddleRecords Sarkozy.PrimeGram
  Sarkozy.SignedDecompCrude Sarkozy.SignedDecomp

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)
local notation "T" => Fin 3 → F

theorem skew_nonstar (hR : ringChar F ≠ 2) (h3 : Fintype.card F%4=3) (h19 : 19 ≤ Fintype.card F)
    (t : ℝ) (f g : T → ℝ) :
    |E2 (fun x y => Kt t x y-Kt t y x) f g| ≤
      (2*√(1+(1-t)^2)/((1-pF⁻¹)*(1-2*pF⁻¹)))*pF⁻¹*
        (√(Enu (fun x => f x^2))*√(Enu (fun y => g y^2))) := by
  let a := 1+(1-t)^2
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hp : 0 ≤ pF := Nat.cast_nonneg _
  have he (x y : T) : Kt t x y =
      gen (-1) 0 (t-1) (y 0) (x 1) (x 2)*gen 0 1 0 (x 0) (y 1) (y 2) := by
    rw [Kt_eq]
    unfold MiddleRecords.chA MiddleRecords.chC MiddleRecords.chB gen
    rw [chiR_swap h3 (y 0) (x 1)]
    ring
  have hin (x : T) (b c z : F) : Kt t x ![b,z,c] = Kt t x ![b,0,c] :=
    Kt_indep_y1 t x _ _ rfl rfl
  have hout (b c : F) (y : T) : (∑ z, Kt t ![b,z,c] y) = 0 := by
    have identity (z : F) : Kt t ![b,z,c] y =
        ((quadraticChar F (y 2-b):ℝ)*(1+(1-t)*(quadraticChar F (c-y 0):ℝ)))*
          (-(quadraticChar F (z-y 0):ℝ)) := by
      rw [Kt_eq]
      change _*(quadraticChar F (y 0-z):ℝ)*_ = _
      rw [chiR_swap h3 (y 0) z]
      change (quadraticChar F (y 2-b):ℝ)*(-(quadraticChar F (z-y 0):ℝ))*(1+(1-t)*(quadraticChar F (c-y 0):ℝ)) = _
      ring
    simp only [identity,←mul_sum,sum_neg_distrib,sumR_chi hR,neg_zero,mul_zero]
  have hL (u : F → ℝ) : (∑ i, ∑ j, (∑ s, gen (-1) 0 (t-1) s i j*u s)^2) ≤
      (a*pF^2)*(∑ s,u s^2) := by
    have h := gen_sq_le hR h3 (-1) 0 (t-1) u
    convert h using 1
    dsimp only [a]
    ring
  have hR' (u : F → ℝ) : (∑ i, ∑ j, (∑ s, gen 0 1 0 s i j*u s)^2) ≤
      pF^2*(∑ s,u s^2) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),one_pow,zero_add,add_zero,one_mul] using gen_sq_le hR h3 0 1 0 u
  have hform (G H : T → ℝ) : |form (Kt t) G H| ≤ (√a*pF^2)*(size G*size H) := by
    unfold form size
    simp only [he]
    have h := tensor_bound _ _ (mul_nonneg ha (sq_nonneg _)) (sq_nonneg _) hL hR' G H
    rw [Real.sqrt_mul ha,Real.sqrt_sq hp] at h
    convert h using 1; ring
  have hraw (G H : T → ℝ) := skew_one_way (Kt t) (mul_nonneg (Real.sqrt_nonneg a) (sq_nonneg pF)) hin hout hform G H
  exact E2_of_l2 hR h19 _ hraw f g

end Sarkozy.RecordInduction.VerifiedFold.Skew
