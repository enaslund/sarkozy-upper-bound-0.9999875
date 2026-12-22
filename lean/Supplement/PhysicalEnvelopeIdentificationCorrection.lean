module

public import Supplement.PhysicalEnvelopeIdentificationDensity
public import Sarkozy.TailCorrelations.Tail

/-! The one-way correction of the 94 twelve-query tail records at physical tail primes. -/
@[expose] public section

namespace Sarkozy.RecordInduction.TailIdentification

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Labellings
  Sarkozy.F7Repair Sarkozy.UpperComparison Sarkozy.TailPrices

/-- At most four distinct projected queries leave any one source of a changed record. -/
theorem projected_source_degree : ∀ (t : PType × PType) (φ : t.1.Pat × t.2.Pat),
    paperFate (true,⟨t,φ⟩) = .changed → ∀ x : t.1.field.Obj × t.2.field.Obj,
      ((projectedQueries t φ).filter fun e => e.1 = x).card ≤ 4 := by
  decide +kernel

variable {p : ℕ} [Fact p.Prime]

section Raw

variable (t : PType × PType) (φ : t.1.Pat × t.2.Pat)
  (hW : WeilBound (ZMod p)) (hp : (81 * 10 ^ 12 : ℝ) ≤ p) (h4 : (2 : ℝ) ^ 512 ≤ p)
  (hc : paperFate (true,⟨t,φ⟩) = .changed)

include h4 in
/-- Joint density of the uncorrected twelve-query graph law relative to its two raw marginals. -/
theorem raw_joint_density (x y : t.1.field.Obj × t.2.field.Obj → ZMod p) :
    let ν := pairLaw (rawLaw t φ hW hp hc) lay0 lay1
    ν.weight (x,y) ≤ ((2 : ℝ) ^ 144) ^ 2 * mX ν x * mY ν y := by
  apply pair_density_of_cross_degree (f₀ := t.1.field) (f₁ := t.2.field)
    hW (by rwa [ZMod.card]) (rawGraph t φ) (raw_nonempty t φ hW hp hc) _ x y
  intro v hv
  exact (newGraph_cross_degree_le_source _ _ (projectedQueries t φ) v hv).trans
    ((projected_source_degree t φ hc _).trans (by decide : 4 ≤ 6))

/-- A centered correlation at most one half suffices to restore both prescribed marginals. -/
noncomputable def correctionData_of_correlation (hne : TailNonempty p) (ρ : ℝ)
    (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2)
    (corr : let ν := pairLaw (rawLaw t φ hW hp hc) lay0 lay1
            CentredBound ν (margX ν) (margY ν) ρ) :
    CorrectionData t φ hW hp hc (hne := hne) where
  U := fineU p
  ρ := ρ
  K := 2 ^ 144
  U_nonneg := fineU_nonneg _
  ρ_nonneg := hρ₀
  ρ_lt_one := by linarith
  K_nonneg := by positivity
  twoF_lt := by
    have hK : (2 : ℝ) ^ 144 / (1 - ρ) ≤ 2 ^ 145 := by
      rw [div_le_iff₀ (by linarith)]
      calc (2 : ℝ) ^ 144 = 2 ^ 145 * (1 / 2) := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc 2 * (fineU p * (1 + 2 ^ 144 / (1 - ρ))) ≤
          2 * ((2 ^ 99 / 2 ^ 256) * (1 + 2 ^ 145)) := by
            have hd : 0 ≤ 1 - ρ := by linarith
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (fineU_le' h4) (add_le_add (le_refl 1) hK) (by positivity) (by positivity))
              (by norm_num)
      _ < 1 := by norm_num
  dens_X x := by
    rw [mX_pairLaw]
    exact raw_layer_density t φ hW hp h4 hc hne 0 x
  dens_Y y := by
    rw [mY_pairLaw, ← tailOld_layer_weight hne t y]
    exact raw_layer_density t φ hW hp h4 hc hne 1 y
  corr := corr
  sup := raw_joint_density t φ hW hp h4 hc

end Raw

/-- Weil gives the one-way correction at the manuscript's tail cutoff. Its centered
correlation bound on the raw graph is `2^81 / √p`. -/
noncomputable def correctionData_of_weil (w : Target.Weil) (h4 : P4 ≤ p) (hne : TailNonempty p)
    (t : PType × PType) (φ : t.1.Pat × t.2.Pat) (hc : paperFate (true,⟨t,φ⟩) = .changed) :
    CorrectionData t φ (weilBound_of_target w p (ne_two_of_P4 p h4))
      (threshold_le_P4.trans (Nat.cast_le.mpr h4)) hc (hne := hne) := by
  have hW := weilBound_of_target w p (ne_two_of_P4 p h4)
  have hp : (81 * 10 ^ 12 : ℝ) ≤ p := threshold_le_P4.trans (Nat.cast_le.mpr h4)
  exact correctionData_of_correlation t φ hW hp (two_pow_512_le_of_P4 p h4) hc hne
    (TailCorrelations.rhoHat * tailR p) TailCorrelations.rhoHat_r_nonneg
    (TailCorrelations.rhoHat_r_le_half h4)
    (TailCorrelations.centredBound_of_corrLe _ _ _ (TailCorrelations.layer_corrLe
      (f₀ := t.1.field) (f₁ := t.2.field) w h4 (rawGraph t φ) (raw_nonempty t φ hW hp hc)))

end Sarkozy.RecordInduction.TailIdentification
