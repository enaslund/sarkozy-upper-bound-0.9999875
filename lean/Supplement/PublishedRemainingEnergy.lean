module

public import Supplement.PublishedResult
public import Supplement.PhysicalSelectedFiniteUpperRemainingEnergy
import all Supplement.PublishedUpperAllocation

/-! The published exponent with the finite-upper comparison and mean paired
at their physical words, and both upper Gram transfers already paid. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.PublishedBound
open Sarkozy.Comparison BlockClosing

section Family
variable (L : Literature) (C : HistoricalCertificates) (P : PrimeEstimates)
  (anchor : StagePrice.AnchorCharges) (records : Repair.MergeLineRecords L.weil (localEstimates L C P))

/-- The empty-upper comparison and means, the uncredited raw words and
the excess changes. The allowance uses unscaled four-energy units. -/
def RemainingEnergyComparison : Prop :=
  let U := upperRecords L C P records
  let grams := middleGrams L C P
  let sides := Repair.ChosenMiddle.sideInputs L.weil (localEstimates L C P) grams
  let R := Repair.signedMiddleRefinements (hMR := L.moving) (hFour := L.four) U sides
  let K := (complementBounds L C P anchor records).toPrefixBounds.toComplementBounds
  let H := Repair.transferSingletonBounds U grams (Repair.blockRefinement_middle R) K
  Repair.FiniteUpper.RemainingEnergyBound U grams H 44.014815264492

theorem jointComparison_of_remaining_energy (remaining : RemainingEnergyComparison L C P anchor records) :
    JointComparison L C P anchor records table13JointPrice := by
  let U := upperRecords L C P records
  let grams := middleGrams L C P
  let sides := Repair.ChosenMiddle.sideInputs L.weil (localEstimates L C P) grams
  let R := Repair.signedMiddleRefinements (hMR := L.moving) (hFour := L.four) U sides
  let K := (complementBounds L C P anchor records).toPrefixBounds.toComplementBounds
  let H := Repair.transferSingletonBounds U grams (Repair.blockRefinement_middle R) K
  have cost : 64*(table13JointPrice:ℝ)-1-2.038462213723=44.014815264492 := by
    rw [table13JointPrice_eq]
    norm_num
  apply transportJoint (Repair.blockRefinement_middle R) K _
  apply Repair.FiniteUpper.jointBound_of_remainingEnergy U grams H L.progression anchor _
  rw [cost]
  exact remaining
end Family

/-- It suffices to price the indicated remainder on the fixed corrected laws. -/
theorem cardinality_of_remaining_energy (L : Literature) (C : HistoricalCertificates)
    (lr : RemainingLRPrices L C)
    (remaining : RemainingEnergyComparison L C (primeEstimates L) (partition L.progression)
      (recordsOfRemainingForms L C (primeEstimates L) (signedPrices_of_lr L C lr))) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) →
      Target.SquareDifferenceFree A → (A.card : ℝ) ≤ K * (N : ℝ) ^ (1 - 1814179/141970826000 : ℝ) :=
  cardinality_of_lr_prices L C lr (jointComparison_of_remaining_energy L C _ _ _ remaining)

/-- The remaining energy test on the fixed laws with all local signed prices proved. -/
theorem cardinality_of_priced_energy (L : Literature) (C : HistoricalCertificates)
    (remaining : RemainingEnergyComparison L C (primeEstimates L) (partition L.progression)
      (recordsOfRemainingForms L C (primeEstimates L) (verifiedSignedPrices L C))) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) →
      Target.SquareDifferenceFree A → (A.card : ℝ) ≤ K * (N : ℝ) ^ (1 - 1814179/141970826000 : ℝ) :=
  cardinality_of_first_failure L C (jointComparison_of_remaining_energy L C _ _ _ remaining)

end Sarkozy.RecordInduction.Selected.PublishedBound
