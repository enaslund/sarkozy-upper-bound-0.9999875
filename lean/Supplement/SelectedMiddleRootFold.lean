module

public import Supplement.SelectedOrbitOperators
public import Sarkozy.NormBoundsPaper4.FoldBlock

/-!
# The two leading features in the selected F21 prime estimate

On the nontrivial translation sector the physical test has mean zero for the
actual marginal. The verified collision bound at 73 and the two-character
remainder bound give an error of at most 80/p on every middle piece.
Consequently a test can violate the selected negative cap only if the
quadratic form of the two leading Paley features is below
−(49/50)p⁻¹ᐟ² times the squared norm of the test.
-/

@[expose] public section

namespace Sarkozy.RecordInduction.VerifiedFold

open Finset Matrix Sarkozy.PartV Sarkozy.Labellings Sarkozy.PrimeGram Sarkozy.SignedComponents
  Sarkozy.SignedDecomp Sarkozy.NormBoundsPaper4 Sarkozy.Recentering

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem remainder_rows : ∀ i : Fin 33, eo73 i ≤ 80 := by decide +kernel

/-- Averaging along the orbit preserves the actual one-layer marginal integral. -/
theorem centered_of_orbitMean_zero {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hne : (injLabellings F (foldGraph (Fin 2))).Nonempty)
    {f : (Fin 3 → F) → ℝ} (hf : orbitMean f = 0) : (m0 hne).weight ⬝ᵥ f = 0 := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hv (x) : ∑ t : F, f (trans t x) = 0 := by
    have h := congrFun hf x
    rw [orbitMean_apply] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hq)
  have ht (t : F) : ∑ x, (m0 hne).weight x * f (trans t x) = (m0 hne).weight ⬝ᵥ f := by
    exact Fintype.sum_equiv (trans t) _ _ (fun x => by
      rw [show (m0 hne).weight (trans t x) = (m0 hne).weight x from m0_translate hne t x])
  apply (mul_eq_zero.mp (show (Fintype.card F : ℝ) * ((m0 hne).weight ⬝ᵥ f) = 0 from ?_)).resolve_left hq
  calc
    _ = ∑ _ : F, (m0 hne).weight ⬝ᵥ f := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ t : F, ∑ x, (m0 hne).weight x * f (trans t x) :=
      sum_congr rfl fun t _ => (ht t).symm
    _ = ∑ x, (m0 hne).weight x * ∑ t : F, f (trans t x) := by
      rw [sum_comm]
      simp only [mul_sum]
    _ = 0 := by simp [hv]

private theorem eo_bound (i : Fin 33) (p : ℕ) [Fact p.Prime] (hX : pieceStart i ≤ p)
    (h7 : 7 ≤ (Fintype.card (ZMod p) : ℝ)) :
    eoC (p : ℝ)⁻¹ (√(p : ℝ))⁻¹ (SignedEstimates.e0 p) (gammaW (F := ZMod p)) 73 ≤ 80 := by
  obtain ⟨hX24,hs1,hs2,-⟩ := table_check i
  have hXp : (XQ i : ℝ) ≤ p := by exact_mod_cast hX
  have hG := gammaW_le (F := ZMod p) h7
  rw [ZMod.card, one_div, Real.sqrt_inv] at hG
  have hLe := atomsAt_le hX24 hXp hs2 hs1 (gammaW_nonneg h7)
    (hG.trans (GammaA_le hX24 hXp hs2 hs1))
  refine le_trans ?_ (by exact_mod_cast remainder_rows i : (eo73 i : ℝ) ≤ 80)
  rw [eoC_eq, eo73, eoPoly_cast]
  exact eoPoly_mono hLe (by norm_num) (by norm_num)

/-- A bound on the actual quadratic error, with both the collision and the
two-character inputs proved for this field. -/
theorem selected_remainder (i : Fin 33) (p : ℕ) [Fact p.Prime] (h3 : p % 4 = 3)
    (hX : pieceStart i ≤ p) (hne : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty)
    (f : (Fin 3 → ZMod p) → ℝ) (hf : orbitMean f = 0) :
    |jointForm hne f f - oForm (m0 hne).weight f f| ≤ 80 * (p : ℝ)⁻¹ * nrm (m0 hne) f ^ 2 := by
  have hP := (table_check i).1.trans hX
  have hR : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h3' : Fintype.card (ZMod p) % 4 = 3 := by rwa [ZMod.card]
  have h19 : 19 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  have h7 : 7 ≤ (Fintype.card (ZMod p) : ℝ) := by exact_mod_cast (by omega : 7 ≤ Fintype.card (ZMod p))
  have h73 := collisionBound_73 hne hR h3' (by rwa [ZMod.card])
  have h := oldDecomp_of_inputs hne hR h3' h19 (abBound hR h3' h19) h73 f f
    (centered_of_orbitMean_zero hne hf) (centered_of_orbitMean_zero hne hf)
  have hN := mip_self_nonneg (m0 hne).nonneg f
  have hnrm : nrm (m0 hne) f ^ 2 = mip (m0 hne).weight f f := by
    rw [Cuts.nrm_sq_eq]; unfold ip FiniteLaw.expect mip
    exact sum_congr rfl fun x _ => by ring
  rw [ZMod.card, Real.mul_self_sqrt hN, ← jointForm_eq, ← hnrm] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (eo_bound i p hX h7) (by positivity)) (sq_nonneg _))

/-- Throughout the middle range the negative-cap inequality holds for every
test whose leading two-feature form stays above the threshold. -/
theorem selected_of_leading (i : Fin 33) (p : ℕ) [Fact p.Prime] (h3 : p % 4 = 3)
    (hX : pieceStart i ≤ p) (hne : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty)
    (f : (Fin 3 → ZMod p) → ℝ) (hf : orbitMean f = 0)
    (hL : -(49/50 * (√(p : ℝ))⁻¹) * nrm (m0 hne) f ^ 2 ≤ oForm (m0 hne).weight f f) :
    -(coefficient i * (√(p : ℝ))⁻¹) * nrm (m0 hne) f ^ 2 ≤ jointForm hne f f := by
  have hp : (4096 : ℝ)^2 ≤ p := by exact_mod_cast (table_check i).1.trans hX
  have hs : (4096 : ℝ) ≤ √(p : ℝ) := by
    calc (4096 : ℝ) = √(4096^2 : ℝ) := by norm_num
         _ ≤ _ := Real.sqrt_le_sqrt hp
  have hr : 0 ≤ (√(p : ℝ))⁻¹ := by positivity
  have hr' : (√(p : ℝ))⁻¹ ≤ (1/4096 : ℝ) := by rw [one_div]; exact inv_anti₀ (by norm_num) hs
  have hcost : 80 * (p : ℝ)⁻¹ ≤ (1/50 : ℝ) * (√(p : ℝ))⁻¹ := by
    have he : (p : ℝ)⁻¹ = (√(p : ℝ))⁻¹ * (√(p : ℝ))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg p)]
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_right hr' hr]
  have hlo := (abs_le.mp (selected_remainder i p h3 hX hne f hf)).1
  have hN := sq_nonneg (nrm (m0 hne) f)
  have h₁ := mul_le_mul_of_nonneg_right hcost hN
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (coefficient_one i) hr) hN
  linarith

/-- Only tests with sufficiently negative coupling of the two leading features
remain in the F21 estimate. -/
def LeadingNegativeEstimate (i : Fin 33) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 → pieceStart i ≤ p → p < pieceStop i →
    ∀ (hne : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty)
      (f : (Fin 3 → ZMod p) → ℝ), orbitMean f = 0 →
      oForm (m0 hne).weight f f < -(49/50 * (√(p : ℝ))⁻¹) * nrm (m0 hne) f ^ 2 →
      -(coefficient i * (√(p : ℝ))⁻¹) * nrm (m0 hne) f ^ 2 ≤ jointForm hne f f

theorem nonInvariant_of_leading {i : Fin 33} (h : LeadingNegativeEstimate i) :
    NonInvariantPrimeEstimate i := by
  intro p _ h3 hX hY hne f hf
  rcases lt_or_ge (oForm (m0 hne).weight f f) _ with hbad | hgood
  · exact h p h3 hX hY hne f hf hbad
  · exact selected_of_leading i p h3 hX hne f hf hgood

end Sarkozy.RecordInduction.VerifiedFold

namespace Sarkozy.RecordInduction.Selected

structure LeadingOperatorInputs : Prop where
  middleFoldPrime : ∀ i, VerifiedFold.LeadingNegativeEstimate i
  middleRootPrime : MiddleRoot.PrimeEstimates
  upperBands : UpperPrime.ActiveBandPrimeInputs

theorem LeadingOperatorInputs.toOrbit (h : LeadingOperatorInputs) : OrbitOperatorInputs :=
  ⟨fun i => VerifiedFold.nonInvariant_of_leading (h.middleFoldPrime i), h.middleRootPrime, h.upperBands⟩

end Sarkozy.RecordInduction.Selected
