module

public import Supplement.SelectedFoldComponentFrame

/-! The separate star, nonstar and removed-query kernels of a single
repaired fold component on the actual half-law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.VerifiedFold.Component
open Finset Matrix Sarkozy.PrimeGram Sarkozy.SignedComponents Sarkozy.SignedEstimates
  Sarkozy.SignedDecomp Sarkozy.SignedDecompCrude Sarkozy.Labellings
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)
local notation "χ" => quadraticChar F

noncomputable def left (t : ℝ) (x y : Fin 3 → F) :=
  chC x y + (1-t)*chB x y + (1-t)*(chB x y*chC x y)
noncomputable def right (u v : ℝ) (x y : Fin 3 → F) :=
  u*chD x y + v*chA x y + u*v*(chD x y*chA x y)
noncomputable def removed (t u v : ℝ) (x y : Fin 3 → F) :=
  (if y 0 = x 1 then (1:ℝ) else 0)*Wp t u v x y

theorem kernel_split (t u v : ℝ) (x y : Fin 3 → F) :
    Vk t u v x y = 1+left t x y+right u v x y + left t x y*right u v x y - removed t u v x y := by
  unfold Vk left right chC chD PrimeGram.chB PrimeGram.chA removed Wp
  rw [two_ind]
  simp only [sub_eq_zero]
  ring

theorem nonstar_bound (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (h19 : 19 ≤ Fintype.card F) {t u v : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (f g : (Fin 3 → F) → ℝ) :
    |E2 (fun x y => left t x y*right u v x y) f g| ≤
      6 / ((1-pF⁻¹)*(1-2*pF⁻¹)) * pF⁻¹ * (√(Enu (fun x => f x^2))*√(Enu (fun x => g x^2))) := by
  have hq : 0 ≤ pF := Nat.cast_nonneg _
  have hu2 : u^2 ≤ 1 := by simpa only [one_pow] using sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2
  have hv2 : v^2 ≤ 1 := by simpa only [one_pow] using sq_le_sq' (abs_le.mp hv).1 (abs_le.mp hv).2
  have ht2 : (1-t)^2 ≤ 1 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')]
  have huv : (u*v)^2 ≤ 1 := by rw [mul_pow]; nlinarith [mul_le_mul hu2 hv2 (sq_nonneg _) zero_le_one]
  have aux (a b c : ℝ) (hs : a^2+b^2+c^2 ≤ 3) (h : F → ℝ) :
      (∑ i, ∑ j, (∑ s, gen a b c s i j*h s)^2) ≤ (3*pF^2)*(∑ s, h s^2) :=
    (gen_sq_le hR h3 a b c h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _))
  have hs : √(3*pF^2)*√(3*pF^2) = 3*pF^2 := Real.mul_self_sqrt (by positivity)
  have hraw (G J : (Fin 3 → F) → ℝ) :
      |∑ x, ∑ y, G x*(left t x y*right u v x y)*J y| ≤
      3*pF^2*(√(∑ x, G x^2)*√(∑ y, J y^2)) := by
    have h1 := aux (-1) (1-t) (-(1-t)) (by nlinarith)
    have h2 := aux u v (u*v) (by linarith)
    have he (x y : Fin 3 → F) : left t x y*right u v x y =
       gen (-1) (1-t) (-(1-t)) (y 0) (x 1) (x 2) * gen u v (u*v) (x 0) (y 1) (y 2) := by
      unfold left right gen chC chD PrimeGram.chB PrimeGram.chA
      rw [chiR_swap h3 (y 0) (x 1)]
      ring
    simp only [he]
    exact (tensor_bound _ _ (by positivity) (by positivity) h1 h2 G J).trans_eq (by rw [hs])
  simpa only [show (2:ℝ)*3=6 by norm_num] using E2_of_l2 hR h19 _ hraw f g

theorem removed_bound (hR : ringChar F ≠ 2) (h19 : 19 ≤ Fintype.card F)
    {t u v : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (f g : (Fin 3 → F) → ℝ) :
    |E2 (removed t u v) f g| ≤ 8*pF⁻¹*(√(Enu (fun x => f x^2))*√(Enu (fun x => g x^2))) := by
  apply pinned_kernel (by norm_num) 1 0 hR h19 _ f g
  intro x y
  have h₁ := one_add_chi_bound (F := F) (s := 1-t) (abs_le.mpr ⟨by linarith,by linarith⟩) (x 2-y 0)
  have h₂ := one_add_chi_bound hu (y 1-x 0)
  have h₃ := one_add_chi_bound hv (y 2-x 0)
  unfold removed Wp
  split
  · simp only [one_mul,abs_mul]
    have := mul_le_mul (mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)) h₃ (abs_nonneg _) (by norm_num)
    linarith
  · simp

end Sarkozy.RecordInduction.VerifiedFold.Component
