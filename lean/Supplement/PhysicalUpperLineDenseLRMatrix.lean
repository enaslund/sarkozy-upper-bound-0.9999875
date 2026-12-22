module
public import Supplement.PhysicalUpperLineDenseLRInventory
public import Sarkozy.MiddleRecords.CollisionMatrix

/-! The weighted Schur test on the physical LR matrix. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix
open Sarkozy.Extraction Sarkozy.ExtractionK
theorem rows (k : Key) : ∑ l,envelope k l*weight l≤12*weight k := by
  rw [Fintype.sum_sum_type]
  rcases k with i|S
  · simp only [envelope,weight,Sum.elim_inl,Sum.elim_inr,mul_one,Finset.sum_coe_sort]
    exact single_gate i
  · simp only [envelope,weight,Sum.elim_inl,Sum.elim_inr,sum_const_zero,add_zero,mul_one]
    exact leaf_gate S.1 S.2

theorem weighted {J : Type*} [Fintype J] (M : J→J→ℂ) (B : J→J→ℕ) (u : J→ℕ) {n : ℕ}
    (sym : ∀ i j,B i j=B j i) (pos : ∀ i,0<u i) (entry : ∀ i j,‖M i j‖≤(B i j:ℝ))
    (bound : ∀ i,∑ j,B i j*u j≤n*u i) : NormLe M (n:ℝ) := by
  intro f g
  let b : J→J→ℝ:=fun i j=>B i j
  have sr := Sarkozy.MiddleRecords.schur_weighted_form b (fun j=>(u j:ℝ))
    (fun i j=>Nat.cast_nonneg _) (fun i j=>by dsimp only [b]; exact_mod_cast sym i j)
    (fun i=>by exact_mod_cast pos i) (Nat.cast_nonneg n)
    (fun i=>by dsimp only [b]; exact_mod_cast bound i) (fun i=>‖g i‖) (fun i=>‖f i‖)
  calc ‖bform M f g‖ ≤ ∑ i, ‖f i‖ * (∑ j, b i j * ‖g j‖) := by
         unfold bform
         apply (norm_sum_le ..).trans
         apply sum_le_sum
         intro i _
         rw [mul_sum]
         apply (norm_sum_le ..).trans
         apply sum_le_sum
         intro j _
         rw [norm_mul,norm_mul,Complex.norm_conj]
         exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (entry i j) (norm_nonneg _)) (norm_nonneg _)).trans_eq
           (mul_assoc _ _ _)
       _ ≤ |∑ i, ‖f i‖ * (∑ j, b i j * ‖g j‖)| := le_abs_self _
       _ ≤ (n:ℝ) * √(∑ i, ‖g i‖^2) * √(∑ i, ‖f i‖^2) := sr
       _ = (n:ℝ) * vnorm f * vnorm g := by unfold vnorm; ring

private theorem matrix_sym (i j : Key) : envelope i j=envelope j i := by
  cases i <;> cases j <;> simp [envelope,singles,or_comm]

theorem norm_of_entries (M : Key→Key→ℂ) (h : ∀ i j,‖M i j‖≤(envelope i j:ℝ)) : NormLe M 12 :=
  weighted M envelope weight matrix_sym (fun j=>by cases j <;> simp [weight]) h rows
end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
