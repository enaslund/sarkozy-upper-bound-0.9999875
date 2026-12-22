module

public import Supplement.MiddleRootGates
public import Sarkozy.MiddlePrimeInputs.Data

/-! Exact rational checks for a common analytic upper bound on the 26 uniform
chamber coefficients. The integer square root rounds the denominator down. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur.Uniform
open Sarkozy.PartV

def gammaRat : ℚ := 5477225576 / 1000000000

noncomputable abbrev gamma : ℝ := (gammaRat : ℝ)

theorem finite_gates : ∀ i : Fin 33, i.val < 26 →
    gammaRat + 4 / ((pieceStart i).sqrt:ℚ) + 64000 / (pieceStart i:ℚ) ≤ (params i .chamber).g := by
  decide +kernel

theorem row_gate (i : Fin 33) (hi : i.val < 26) {p : ℕ} (hX : pieceStart i ≤ p) :
    gamma + 4 * (Real.sqrt p)⁻¹ + 64000 * (p:ℝ)⁻¹ ≤ ((params i .chamber).g : ℝ) := by
  have h0 := MiddlePrimeInputs.pieceStart_ge i
  have hs : 0 < ((pieceStart i).sqrt:ℝ) := by
    have : 0 < (pieceStart i).sqrt := Nat.sqrt_pos.mpr (by omega)
    exact_mod_cast this
  have hp : (0 : ℝ) < pieceStart i := by exact_mod_cast (show 0 < pieceStart i by omega)
  have hx : (pieceStart i : ℝ) ≤ p := by exact_mod_cast hX
  have L : ((pieceStart i).sqrt : ℝ) ≤ Real.sqrt p := by
    apply (Real.le_sqrt hs.le (by positivity)).mpr
    exact_mod_cast (Nat.sqrt_le' (pieceStart i)).trans hX
  have B : gamma + 4 / ((pieceStart i).sqrt:ℝ) + 64000 / (pieceStart i:ℝ) ≤ ((params i .chamber).g:ℝ) := by
    have hb := (Rat.cast_le (K:=ℝ)).mpr (finite_gates i hi)
    push_cast at hb
    exact hb
  rw [div_eq_mul_inv,div_eq_mul_inv] at B
  apply le_trans _ B
  exact add_le_add (add_le_add (le_rfl (a:=gamma)) (mul_le_mul_of_nonneg_left (inv_anti₀ hs L) (by norm_num : (0:ℝ)≤4)))
    (mul_le_mul_of_nonneg_left (inv_anti₀ hp hx) (by norm_num : (0:ℝ)≤64000))

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur.Uniform
