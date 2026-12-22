module

public import Supplement.SelectedSignedCollision
public import Sarkozy.SignedDecompCrude.RecordPaper
public import Sarkozy.SignedDecompCrude.Uniform

/-! The removed query of the signed record has one pinned coordinate. Keeping
the physical half-support in the Schur test halves its coarse price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.VerifiedFold

open Finset Sarkozy.PrimeGram Sarkozy.SignedDecomp Sarkozy.SignedDecompCrude Sarkozy.SignedComponents
open Sarkozy.SignedEstimates

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)

private theorem coord_slice (hR : ringChar F ≠ 2) (h19 : 19 ≤ Fintype.card F) (j : Fin 3) (a : F) :
    (∑ x, hfI x * (if x j = a then 1 else 0)) = Hcard (F := F) / pF := by
  have h := Enu_coordinate hR h19 j (fun v => if v=a then (1:ℝ) else 0)
  simp only [Enu,←sum_div,sum_ite_eq',mem_univ,ite_true] at h
  have hH := Hcard_pos (F := F) hR h19
  field_simp at h ⊢
  linarith

/-- Weighted Schur estimate for a kernel supported on a single pinned coordinate. -/
theorem pinned_kernel {K : (Fin 3 → F) → (Fin 3 → F) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (i j : Fin 3) (hR : ringChar F ≠ 2) (h19 : 19 ≤ Fintype.card F)
    (hK : ∀ x y, |K x y| ≤ (if y j = x i then 1 else 0)*c) (f g : (Fin 3 → F) → ℝ) :
    |E2 K f g| ≤ c * pF⁻¹ * (√(Enu (fun x => f x ^ 2)) * √(Enu (fun x => g x ^ 2))) := by
  let H := Hcard (F := F)
  let M := fun x y => hfI x * hfI y * K x y
  have hH : 0 < H := Hcard_pos hR h19
  have hp : 0 < pF := Nat.cast_pos.mpr Fintype.card_pos
  have hp19 : 19 ≤ pF := by exact_mod_cast h19
  have hrow (x : Fin 3 → F) : (∑ y, |M x y|) ≤ H/pF*c := by
    rw [←coord_slice hR h19 j (x i),sum_mul]
    apply sum_le_sum
    intro y _
    dsimp [M]
    by_cases hx : HF x <;> by_cases hy : HF y <;> simp [hfI,hx,hy]
    · simpa only [ite_mul,one_mul,zero_mul] using hK x y
    · split <;> simp [hc]
  have hcol (y : Fin 3 → F) : (∑ x, |M x y|) ≤ H/pF*c := by
    rw [←coord_slice hR h19 i (y j),sum_mul]
    apply sum_le_sum
    intro x _
    dsimp [M]
    by_cases hx : HF x <;> by_cases hy : HF y <;> simp [hfI,hx,hy]
    · simpa only [ite_mul,one_mul,zero_mul,eq_comm] using hK x y
    · split <;> simp [hc]
  have he : E2 K f g = E2 M f g := by
    unfold E2
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    by_cases hx : HF x <;> by_cases hy : HF y <;> simp [M,hfI,hx,hy]
  have h := E2_of_l2 hR h19 M (c := H/pF*c/pF^2) (fun G J => by
    have ht := schur_bound M (mul_nonneg (div_nonneg hH.le hp.le) hc) hrow hcol G J
    rwa [div_mul_cancel₀ _ (pow_ne_zero _ hp.ne')]) f g
  have hc' : 2*(H/pF*c/pF^2)/((1-pF⁻¹)*(1-2*pF⁻¹)) = c := by
    dsimp [H]
    rw [Hcard_eq hR]
    have h1 : pF-1 ≠ 0 := by linarith
    have h2 : pF-2 ≠ 0 := by linarith
    field_simp
  rw [he]
  rwa [hc'] at h

theorem signed_removed (hR : ringChar F ≠ 2) (h19 : 19 ≤ Fintype.card F) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : RemovedBound (F := F) t (4*(2-t)) := by
  exact pinned_kernel (by linarith) 1 0 hR h19 (krq_abs_le ht0 ht1)

end Sarkozy.RecordInduction.VerifiedFold
