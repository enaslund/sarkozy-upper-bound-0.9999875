module

public import Supplement.FoldTranslationSectors

/-! On all 33 selected pieces the translation-invariant F21 error is
smaller than the published prime coefficient. Only the orthogonal
complement of that sector needs a physical lower estimate. -/

@[expose] public section

namespace Sarkozy.RecordInduction.VerifiedFold

open Finset Matrix Sarkozy.PrimeGram Sarkozy.SignedComponents Sarkozy.SignedEstimates
  Sarkozy.MiddleRecords Sarkozy.PartV Sarkozy.Labellings Sarkozy.Recentering
  Sarkozy.Cuts Sarkozy.BlockInputs

private theorem invariant_price {n z E N Q : ℝ} (hn : 65536 ≤ n)
    (hz : 1 - 14 * n⁻¹ ≤ z) (hE : 0 ≤ E) (hN : 0 ≤ N)
    (hd : E ≤ N / (1 - e0 n))
    (hQ : -(2 * n⁻¹ / (1 - n⁻¹) + 36 / n) * E ≤ Q) :
    -(√n)⁻¹ * N ≤ z⁻¹ * Q := by
  have hn0 : 0 < n := by linarith
  have hn2 : n⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div, div_le_div_iff₀ hn0 (by norm_num)]; linarith
  have hz2 : 1/2 ≤ z := by
    have h : 14 * n⁻¹ ≤ 1/2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hn0]; linarith
    linarith
  have he : e0 n ≤ 1/2 := by
    have h3 : 0 < n - 3 := by linarith
    have h4 : 0 < n - 4 := by linarith
    rw [e0, div_le_iff₀ (mul_pos h3 h4)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ n-20) (by linarith : 0 ≤ n-1)]
  have hE2 : E ≤ 2 * N := by
    apply hd.trans
    rw [div_le_iff₀ (by linarith : 0 < 1-e0 n)]
    nlinarith [mul_nonneg hN (by linarith : 0 ≤ 1/2-e0 n)]
  have h40 : 2 * n⁻¹ / (1 - n⁻¹) + 36/n ≤ 40/n := by
    have h : 2/(1-n⁻¹) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    calc _ = (2/(1-n⁻¹) + 36)/n := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hn0.le
  have hQ' : -(80/n) * N ≤ Q := by
    have h := mul_le_mul h40 hE2 hE (by positivity)
    calc -(80/n) * N = -(40/n * (2*N)) := by ring
      _ ≤ -((2 * n⁻¹ / (1 - n⁻¹) + 36/n) * E) := neg_le_neg h
      _ ≤ Q := by simpa only [neg_mul] using hQ
  have h160 : -(160/n) * N ≤ z⁻¹ * Q := by
    have hz0 : 0 < z := by linarith
    rw [← div_eq_inv_mul, le_div_iff₀ hz0]
    have h := mul_le_mul_of_nonneg_left hz2 (show 0 ≤ (160/n)*N by positivity)
    calc -(160/n) * N * z = -(160/n * N * z) := by ring
      _ ≤ -(160/n * N * (1/2)) := neg_le_neg h
      _ = -(80/n) * N := by ring
      _ ≤ Q := hQ'
  refine le_trans ?_ h160
  have hs : 160 ≤ √n := (Real.le_sqrt (by norm_num) hn0.le).mpr (by linarith)
  have hn' := Real.mul_self_sqrt hn0.le
  have hs0 := Real.sqrt_pos.mpr hn0
  have h160' : 160/n ≤ (√n)⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hn0 hs0]
    nlinarith [mul_le_mul_of_nonneg_right hs hs0.le]
  exact mul_le_mul_of_nonneg_right (neg_le_neg h160') hN

private theorem selected_sizes : ∀ i : Fin 33,
    65536 ≤ pieceStart i ∧ 0 < q i ∧ q i ≤ 1/1000 ∧ 0 ≤ r i := by decide +kernel

theorem coefficient_one (i : Fin 33) : 1 ≤ coefficient i := by
  obtain ⟨_, hq, hq', hr⟩ := selected_sizes i
  have hqR := (Rat.cast_le (K := ℝ)).mpr hq'
  push_cast at hqR
  have hrR : 0 ≤ (r i : ℝ) := by exact_mod_cast hr
  have he := eo_ge (by exact_mod_cast hq : 0 < (q i : ℝ)) hqR hrR
  unfold coefficient
  nlinarith [mul_nonneg (by linarith : 0 ≤ eo (q i) (r i) - 1) hrR]

theorem selected_invariant (i : Fin 33) (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (hX : pieceStart i ≤ p) (hne : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty)
    (f : (Fin 3 → ZMod p) → ℝ) (hf : ShiftInvariant f) :
    -(coefficient i * (√(p : ℝ))⁻¹) * nrm (m0 hne) f ^ 2 ≤ jointForm hne f f := by
  have hn := (selected_sizes i).1.trans hX
  have hR : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h3 : Fintype.card (ZMod p) % 4 = 3 := by rwa [ZMod.card]
  have h19 : 19 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  have hE := Enu_sq hne hR h3 h19 f
  have hZ := (z0_bounds hne hR h3 h19).1
  have hQ := invariant_kernel_lower hR h3 h19 f hf
  have hN := mip_self_nonneg (m0 hne).nonneg f
  have hnrm : nrm (m0 hne) f ^ 2 = mip (m0 hne).weight f f := by
    rw [nrm_sq_eq]; unfold ip FiniteLaw.expect mip
    exact sum_congr rfl fun x _ => by ring
  have he : 0 ≤ Enu (fun x => f x ^ 2) := sum_nonneg fun x _ =>
    div_nonneg (mul_nonneg (hfI_nonneg' x) (sq_nonneg _)) (Hcard_pos hR h19).le
  rw [ZMod.card] at hQ hZ hE
  rw [jointForm_eq, dot_C0 hne hR h19]
  rw [hnrm]
  refine le_trans ?_ (invariant_price (by exact_mod_cast hn) hZ he hN hE hQ)
  exact mul_le_mul_of_nonneg_right (neg_le_neg (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (coefficient_one i)
      (inv_nonneg.mpr (Real.sqrt_nonneg (p : ℝ))))) hN

/-- The remaining F21 estimate tests precisely functions with zero mean on
each orbit of the simultaneous translations of the three labels. -/
def NonInvariantPrimeEstimate (i : Fin 33) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 → pieceStart i ≤ p → p < pieceStop i →
    ∀ (hne : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty)
      (f : (Fin 3 → ZMod p) → ℝ), orbitMean f = 0 →
      -(coefficient i * (√(p : ℝ))⁻¹) * nrm (m0 hne) f ^ 2 ≤ jointForm hne f f

theorem primeEstimate_of_nonInvariant {i : Fin 33} (h : NonInvariantPrimeEstimate i) :
    PrimeEstimate i := by
  intro p _ hp hX hY hne f
  let e : (foldLayer.cut.Half → ZMod p) ≃ (Fin 3 → ZMod p) :=
    ⟨fun x => x ∘ foldChart, fun x v => x v.1.1, fun x => funext fun v =>
      congrArg x (foldChart_surj v), fun _ => rfl⟩
  let g := f ∘ e.symm
  have hn : nrm (actLaw foldLayer hne) f ^ 2 = nrm (m0 hne) g ^ 2 := by
    rw [nrm_sq_expect, nrm_sq_expect]
    refine Fintype.sum_equiv e _ _ fun x => ?_
    change (foldLayer.halfLaw hne).weight x * actDens foldLayer hne x * f x ^ 2 =
      (m0 hne).weight (x ∘ foldChart) * f (e.symm (e x)) ^ 2
    rw [halfLaw_mul_actDens, Equiv.symm_apply_apply]
  have hj : jointForm hne g g = foldLayer.cutForm hne f f := by
    rw [← foldLayer.expect_cut_form hne f f]
    apply (K0 hne).expect_congr
    intro y
    have hl : e (foldLayer.halfL y) = lay y 0 := rfl
    have hr : e (foldLayer.halfR y) = lay y 1 := by
      funext o
      change y (o, 1 - (0 : Fin 2)) = y (o, 1)
      rw [sub_zero]
    change f (e.symm (lay y 0)) * f (e.symm (lay y 1)) = _
    rw [← hl, ← hr, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [actForm_eq foldLayer hne f f, hn]
  change _ ≤ foldLayer.cutForm hne f f
  rw [← hj]
  exact physical_sectors hne _ (selected_invariant i p hp hX hne) (h p hp hX hY hne) g

end Sarkozy.RecordInduction.VerifiedFold
