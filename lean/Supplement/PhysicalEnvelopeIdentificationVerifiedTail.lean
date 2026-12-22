module

public import Supplement.PhysicalEnvelopeIdentificationCorrectedLaw
public import Supplement.PhysicalEnvelopeIdentificationCorrection

/-! The twelve-query accepted tail law and a coarse charge for its corrections,
derived on the actual large primes from Weil's character-sum estimate. -/
@[expose] public section

namespace Sarkozy.RecordInduction.TailIdentification

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperComparison Sarkozy.TailPrices
  Sarkozy.PartVRecords Sarkozy.Mixing Sarkozy.Labellings Sarkozy.F7Repair Sarkozy.TailCorrelations Sarkozy.RecordExpansion

variable {p : ℕ} [Fact p.Prime] (w : Target.Weil) (h4 : P4 ≤ p)

noncomputable abbrev physicalCorrections : RecordCorrections w h4 (ComparisonLawPaper.tailNe w h4) :=
  correctionData_of_weil w h4 (ComparisonLawPaper.tailNe w h4)

noncomputable abbrev physicalReplacements :=
  correctedReplacements w h4 (ComparisonLawPaper.tailNe w h4) (physicalCorrections w h4)

noncomputable def correctedTwelveLaw := twelveLaw (ComparisonLawPaper.tailNe w h4) (physicalReplacements w h4)

theorem physical_corrected_marginals :
    OnTwelve (correctedTwelveLaw w h4) ∧ HasUniformMarginals (correctedTwelveLaw w h4) ∧
      ∀ (b : Bool) (v : ZMod 6) (x y : ZMod p),
        srcWeight (TraceMixing.pairJoint (correctedTwelveLaw w h4) (paperSource b v) (paperTarget b v)) (x,y) =
          omegaWeight p x y :=
  corrected_mixture_marginals w h4 _ (physicalCorrections w h4)

/-- At primes of class three the earlier six-query family and the corrected
twelve-query family differ on a product of one-slot indicator functions. -/
theorem old_and_corrected_product (hp3 : p%4 = 3) {hne : TailNonempty p} (R : TailRecordInputs p hne) :
    ∃ f : Slot → ZMod p → ℝ, (∀ v x, f v x = 0 ∨ f v x = 1) ∧
      0 < R.rest.law.expect (fun z => ∏ v, f v (z v)) ∧
      (correctedTwelveLaw w h4).expect (fun z => ∏ v, f v (z v)) = 0 :=
  product_test_of_twelve_support (tailWeil w h4) (tailLarge h4) hp3 R _ (physical_corrected_marginals w h4).1

variable (t : PType × PType) (φ : t.1.Pat × t.2.Pat) (hc : paperFate (true,⟨t,φ⟩) = .changed)

noncomputable abbrev physicalGraph :=
  correctedGraph w h4 (ComparisonLawPaper.tailNe w h4) (physicalCorrections w h4) t φ hc

theorem physical_corrected_halves :
    let μ := (physicalGraph w h4 t φ hc).toTailF7.data.lam
    let m := oldHalf (tailOld p (ComparisonLawPaper.tailNe w h4) t)
    (∀ f, μ.expect (fun y => f (lay0 y)) = m.expect f) ∧ (∀ g, μ.expect (fun y => g (lay1 y)) = m.expect g) :=
  corrected_halves w h4 _ (physicalCorrections w h4) t φ hc

/-- The correction has the same numerical one-way parameters as the coarse six-query
estimate. Its old and new graph laws enter its own operator bracket. -/
theorem physical_record_price (e : ChangeType) :
    (physicalGraph w h4 t φ hc).toTailF7.toRepair.C e ≤ 2^83 * tailR p := by
  let T := tailCorr w h4 (ComparisonLawPaper.tailNe w h4) t φ
  have h := T.C_le e
  have he : (physicalGraph w h4 t φ hc).toTailF7.toRepair.C e = T.toRepair.C e := by
    rw [TailF7.toRepair_C,TailCorr.toRepair,TailF7.toRepair_C]
    let c (u : ℝ) := rhoHat * tailR p +
      (rhoHat * tailR p * (1 + 2 * (u * (1 + 2^144 / (1 - rhoHat * tailR p)))) + u^2) / (1-u)
    change c (fineU p) = c (fineU (Fintype.card (ZMod p)))
    rw [ZMod.card]
  exact he.le.trans (h.trans (mul_le_mul_of_nonneg_right tailConst_rhoHat_le (tailR_nonneg p)))

noncomputable def repairCharge (e : ChangeType) : ℝ :=
  ∑ i : UpIdx, if h : paperFate i = .changed then
    upCoeff tailWeights (tailR p) i *
      (match i, h with
      | (true,⟨t',φ'⟩), hc' => (physicalGraph w h4 t' φ' hc').toTailF7.toRepair.C e
      | (false,⟨t',φ'⟩), hc' => (folded_ne_changed t' φ' hc').elim)
    else 0

/-- The weighted repair prices of the actual 94 changes. -/
theorem physical_repair_sum (e : ChangeType) : repairCharge w h4 e ≤ 2^102 * tailR p ^ 3 := by
  unfold repairCharge
  apply le_trans _ (coarse_repair_price (tailR_nonneg p) (tailR_le h4))
  rw [sum_filter]
  apply sum_le_sum
  rintro ⟨act,⟨s,ψ⟩⟩ _
  cases act
  · have hn := folded_ne_changed s ψ
    simp [hn]
  · by_cases h : paperFate (true,⟨s,ψ⟩) = .changed
    · simp only [dite_eq_left h,ite_eq_left h]
      exact mul_le_mul_of_nonneg_left (physical_record_price w h4 s ψ h e)
        (upCoeff_nonneg _ (tailR_nonneg p) _)
    · simp [h]

end Sarkozy.RecordInduction.TailIdentification
