module

public import Supplement.PublishedHigherEnergy
public import Supplement.PhysicalSelectedFiniteUpperEmptyEnergy
import all Supplement.PublishedUpperAllocation

/-! The published exponent with the finite-upper comparison and mean paired
at their physical words, and both upper Gram transfers already paid. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.PublishedBound
open Sarkozy.Comparison BlockClosing

section Family
variable (L : Literature) (C : HistoricalCertificates) (P : PrimeEstimates)
  (anchor : StagePrice.AnchorCharges) (records : Repair.MergeLineRecords L.weil (localEstimates L C P))

/-- The comparison and both means with every nonempty finite-upper change already charged. -/
def EmptyUpperComparison : Prop :=
  let U := upperRecords L C P records
  let grams := middleGrams L C P
  let sides := Repair.ChosenMiddle.sideInputs L.weil (localEstimates L C P) grams
  let R := Repair.signedMiddleRefinements (hMR := L.moving) (hFour := L.four) U sides
  let K := (complementBounds L C P anchor records).toPrefixBounds.toComplementBounds
  let H := Repair.transferSingletonBounds U grams (Repair.blockRefinement_middle R) K
  Repair.FiniteUpper.EmptyUpperBound U grams H 43.579842288831

theorem after_raw_of_empty_upper (paid : EmptyUpperComparison L C P anchor records) :
    EnergyAfterRawComparison L C P anchor records := by
  let U := upperRecords L C P records
  let grams := middleGrams L C P
  let sides := Repair.ChosenMiddle.sideInputs L.weil (localEstimates L C P) grams
  let R := Repair.signedMiddleRefinements (hMR := L.moving) (hFour := L.four) U sides
  let K := (complementBounds L C P anchor records).toPrefixBounds.toComplementBounds
  let H := Repair.transferSingletonBounds U grams (Repair.blockRefinement_middle R) K
  exact Repair.FiniteUpper.afterRaw_of_markedEmptyUpper U grams H L.progression anchor paid
end Family

/-- The published cardinality bound from the remaining empty-upper energy inequality. -/
theorem cardinality_of_empty_upper (L : Literature) (C : HistoricalCertificates)
    (paid : EmptyUpperComparison L C (primeEstimates L) (partition L.progression)
      (recordsOfRemainingForms L C (primeEstimates L) (verifiedSignedPrices L C))) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) →
      Target.SquareDifferenceFree A → (A.card : ℝ) ≤ K * (N : ℝ) ^ (1 - 1814179/141970826000 : ℝ) :=
  cardinality_of_energy_after_raw L C (after_raw_of_empty_upper L C _ _ _ paid)

end Sarkozy.RecordInduction.Selected.PublishedBound
