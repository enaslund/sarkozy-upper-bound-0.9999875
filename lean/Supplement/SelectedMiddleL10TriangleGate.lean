module

public import Supplement.SelectedMiddleL10Density

/-! Certified slack of the published negative L10 chamber caps after deleting
coincidences from the two independent directed triangles. -/
@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRoot.L10.Incidence
open Sarkozy.PartV Sarkozy.MiddlePrimeInputs

theorem lower_gate (i : Fin 33) {p : ℕ} (hp : pieceStart i ≤ p) :
    (1 + 10/(p:ℝ))*Real.sqrt (3/(p:ℝ)) + 74/(p:ℝ) ≤ (params i .one).g*(Real.sqrt p)⁻¹ := by
  let a : ℚ := 1732051/1000000
  have gate : ∀ j : Fin 33, a ≤ (params j .one).g ∧ (75:ℚ)^2 ≤ ((params j .one).g-a)^2 * pieceStart j := by
    decide +kernel
  let g : ℝ := (params i .one).g
  have hg : (a:ℝ) ≤ g := by dsimp only [g]; exact_mod_cast (gate i).1
  have hcost : (75:ℝ)^2 ≤ (g-a)^2 * (pieceStart i) := by dsimp only [g]; exact_mod_cast (gate i).2
  have hpp : (pieceStart i:ℝ) ≤ p := by exact_mod_cast hp
  have hcost' := hcost.trans (mul_le_mul_of_nonneg_left hpp (sq_nonneg (g-a)))
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by have := pieceStart_ge i; omega)
  have hsp : 4096 ≤ Real.sqrt (p:ℝ) := (Real.le_sqrt (by norm_num) hp0.le).mpr
    (by exact_mod_cast (pieceStart_ge i).trans hp)
  have ha : Real.sqrt (3:ℝ) ≤ (a:ℝ) := (Real.sqrt_le_iff).mpr (by norm_num [a])
  have hleft : 75 ≤ (g-a)*Real.sqrt p := by
    apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr hg) (Real.sqrt_nonneg _))
    rwa [mul_pow,Real.sq_sqrt hp0.le]
  rw [Real.sqrt_div (by norm_num),← div_eq_mul_inv,le_div_iff₀ (Real.sqrt_pos.mpr hp0)]
  change _ ≤ g
  have hsq := Real.mul_self_sqrt hp0.le
  have ha2 : Real.sqrt (3:ℝ) ≤ 2 := (Real.sqrt_le_iff).mpr (by norm_num)
  have hsmall : 10*Real.sqrt (3:ℝ) ≤ Real.sqrt p := by linarith
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hp0),hp0.ne']
  have hb := mul_le_mul_of_nonneg_right hleft (Real.sqrt_nonneg (p:ℝ))
  rw [mul_assoc,hsq] at hb
  have hc := mul_le_mul_of_nonneg_right ha hp0.le
  nlinarith only [hb,hc,hsmall,hsq,Real.sq_sqrt hp0.le]

end Sarkozy.RecordInduction.MiddleRoot.L10.Incidence
