module

public import Supplement.PublishedEmptyUpper
public import Supplement.PhysicalSelectedFiniteUpperMiddleCredit
import all Supplement.PublishedUpperAllocation

/-! The published exponent with the finite-upper comparison and mean paired
at their physical words, and both upper Gram transfers already paid. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.PublishedBound
open Sarkozy.Comparison BlockClosing

section Family
variable (L : Literature) (C : HistoricalCertificates) (P : PrimeEstimates)
  (anchor : StagePrice.AnchorCharges) (records : Repair.MergeLineRecords L.weil (localEstimates L C P))

/-- The empty-upper signed comparison together with the remaining positive tagged credits. -/
def RetainedMiddleComparison : Prop :=
  let U := upperRecords L C P records
  let grams := middleGrams L C P
  let sides := Repair.ChosenMiddle.sideInputs L.weil (localEstimates L C P) grams
  let R := Repair.signedMiddleRefinements (hMR := L.moving) (hFour := L.four) U sides
  let K := (complementBounds L C P anchor records).toPrefixBounds.toComplementBounds
  let H := Repair.transferSingletonBounds U grams (Repair.blockRefinement_middle R) K
  Repair.FiniteUpper.MiddleComparisonBound U grams H 44.579453384831

theorem empty_upper_of_retained_middle (paid : RetainedMiddleComparison L C P anchor records) :
    EmptyUpperComparison L C P anchor records := by
  let U := upperRecords L C P records
  let grams := middleGrams L C P
  let sides := Repair.ChosenMiddle.sideInputs L.weil (localEstimates L C P) grams
  let R := Repair.signedMiddleRefinements (hMR := L.moving) (hFour := L.four) U sides
  let K := (complementBounds L C P anchor records).toPrefixBounds.toComplementBounds
  let H := Repair.transferSingletonBounds U grams (Repair.blockRefinement_middle R) K
  apply Repair.FiniteUpper.emptyUpper_of_middleComparison U grams H anchor
  rw [show (43.579842288831:ℝ)+1-0.000388904=44.579453384831 by norm_num]
  exact paid
end Family

/-- The published cardinality bound with the empty-upper means also converted to explicit credits. -/
theorem cardinality_of_retained_middle (L : Literature) (C : HistoricalCertificates)
    (paid : RetainedMiddleComparison L C (primeEstimates L) (partition L.progression)
      (recordsOfRemainingForms L C (primeEstimates L) (verifiedSignedPrices L C))) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) →
      Target.SquareDifferenceFree A → (A.card : ℝ) ≤ K * (N : ℝ) ^ (1 - 1814179/141970826000 : ℝ) :=
  cardinality_of_empty_upper L C (empty_upper_of_retained_middle L C _ _ _ paid)

end Sarkozy.RecordInduction.Selected.PublishedBound
