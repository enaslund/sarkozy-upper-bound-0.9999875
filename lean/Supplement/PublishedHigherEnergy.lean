module

public import Supplement.PublishedRemainingEnergy
public import Supplement.PhysicalSelectedFiniteUpperHigherResidual
import all Supplement.PublishedUpperAllocation

/-! The published exponent with the finite-upper comparison and mean paired
at their physical words, and both upper Gram transfers already paid. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.PublishedBound
open Sarkozy.Comparison BlockClosing

section Family
variable (L : Literature) (C : HistoricalCertificates) (P : PrimeEstimates)
  (anchor : StagePrice.AnchorCharges) (records : Repair.MergeLineRecords L.weil (localEstimates L C P))

/-- The two empty-upper means and comparison, together with the physical
excess from the changed records. The higher raw comparison words are paid. -/
def EnergyAfterRawComparison : Prop :=
  let U := upperRecords L C P records
  let grams := middleGrams L C P
  let sides := Repair.ChosenMiddle.sideInputs L.weil (localEstimates L C P) grams
  let R := Repair.signedMiddleRefinements (hMR := L.moving) (hFour := L.four) U sides
  let K := (complementBounds L C P anchor records).toPrefixBounds.toComplementBounds
  let H := Repair.transferSingletonBounds U grams (Repair.blockRefinement_middle R) K
  Repair.FiniteUpper.EnergyAfterRawBound U grams H 43.846203266532

theorem remaining_energy_of_after_raw (paid : EnergyAfterRawComparison L C P anchor records) :
    RemainingEnergyComparison L C P anchor records := by
  let U := upperRecords L C P records
  let grams := middleGrams L C P
  let sides := Repair.ChosenMiddle.sideInputs L.weil (localEstimates L C P) grams
  let R := Repair.signedMiddleRefinements (hMR := L.moving) (hFour := L.four) U sides
  let K := (complementBounds L C P anchor records).toPrefixBounds.toComplementBounds
  let H := Repair.transferSingletonBounds U grams (Repair.blockRefinement_middle R) K
  apply Repair.FiniteUpper.remaining_of_higher_price U grams H L.progression anchor
  rw [show (44.014815264492:ℝ)-63*0.002676380920=43.846203266532 by norm_num]
  exact paid
end Family

/-- The exact exponent with the uncredited higher raw comparison terms discharged. -/
theorem cardinality_of_energy_after_raw (L : Literature) (C : HistoricalCertificates)
    (paid : EnergyAfterRawComparison L C (primeEstimates L) (partition L.progression)
      (recordsOfRemainingForms L C (primeEstimates L) (verifiedSignedPrices L C))) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) →
      Target.SquareDifferenceFree A → (A.card : ℝ) ≤ K * (N : ℝ) ^ (1 - 1814179/141970826000 : ℝ) :=
  cardinality_of_priced_energy L C (remaining_energy_of_after_raw L C _ _ _ paid)

end Sarkozy.RecordInduction.Selected.PublishedBound
