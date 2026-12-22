module

public import Supplement.FourCycleElementary
public import Supplement.PhysicalUpperLineRecordEmission
public import Supplement.SelectedMiddleAnalyticRemainders
public import Supplement.SelectedUpperRowConditions
public import Supplement.PhysicalSelectedJointSingletonCoefficient
public import Supplement.SelectedClosingTable13
public import Supplement.SelectedPhysicalTheorem
public import Supplement.HistoricalOriginalArchive

/-! The published bound with a single priced comparison on an explicitly chosen
family of physical laws. All numerical prices in the last closing step are rational. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.PublishedBound

open Sarkozy.RecordInduction.BlockClosing

/-- The three external inputs in the normalization used by the manuscript. -/
structure Literature : Prop where
  curves : Target.MovingTrace.LiteratureCurves
  ahlgrenOno : Target.AhlgrenOno
  progression : Target.BMOR

theorem Literature.weil (L : Literature) : Target.Weil := L.curves.weil_and_movingRoot.1
theorem Literature.moving (L : Literature) : Target.MovingRoot := L.curves.weil_and_movingRoot.2
theorem Literature.four (_ : Literature) : Target.FourCycle := DLK.Incidence.fourCycle

/-- The packed LL20 and LL22 streams must pass exact integer checks on their
own decoded leaves, endpoints, total mass, and anchor budgets. -/
structure HistoricalCertificates : Prop where
  ll20 : ∃ chunks, HistoricalHigh.acceptsGap .ll20 chunks = true
  ll22 : ∃ chunks, HistoricalHigh.acceptsGap .ll22 chunks = true

/-- An exact replay at both printed integer grids supplies the certificate inputs. -/
theorem HistoricalCertificates.of_original_spans
    (ll20 : HistoricalHigh.OriginalSpan .ll20) (ll22 : HistoricalHigh.OriginalSpan .ll22) :
    HistoricalCertificates :=
  ⟨HistoricalHigh.accepts_original .chamber ll20, HistoricalHigh.accepts_original .layer ll22⟩

/-- At selected primes below 10^24, the ordinary two-layer L folded marginal
must fit the band price in the matching measure at every positive middle label. -/
structure PrimeEstimates : Prop where
  upper : ∀ k, UpperPrime.JointRows.MiddleRange.Rows k

private theorem upperInputs (L : Literature) (C : HistoricalCertificates) (P : PrimeEstimates) :
    UpperPrime.HistoricalResidualBandInputs :=
  ⟨fun k => (P.upper k).toPrimeResidualRows L.curves.toTwoVariable L.weil L.moving, (HistoricalHigh.paid_iff_tokens .chamber).mpr C.ll20,
    (HistoricalHigh.paid_iff_tokens .layer).mpr C.ll22⟩

/-- All local operator inputs obtained from the preceding conditions. -/
theorem localEstimates (L : Literature) (C : HistoricalCertificates) (P : PrimeEstimates) : LocalInputs :=
  localInputs_of_operators L.weil L.moving L.four L.ahlgrenOno (MiddleRoot.individualLowerCoherentLayer_verified L.weil L.ahlgrenOno L.four) (upperInputs L C P)

section PhysicalFamily

variable (L : Literature) (C : HistoricalCertificates) (P : PrimeEstimates)
  (anchor : StagePrice.AnchorCharges) (records : Repair.MergeLineRecords L.weil (localEstimates L C P))

/-- All 92 upper changes, including the chosen eight LR/RL laws. -/
noncomputable def upperRecords :=
  records.completed L.four

/-- The Gram data determined by the selected middle local laws. -/
theorem middleGrams : Repair.ChosenMiddle.FoldGrams L.weil (localEstimates L C P) :=
  Repair.ChosenMiddle.foldGrams_of_prime L.weil (Repair.ChosenMiddle.primeFolds_of_centered L.weil
    (Repair.ChosenMiddle.centeredPrimeGrams L.weil (localEstimates L C P)))

include anchor in
/-- The proved middle and prefix budgets on the chosen comparison family. -/
theorem complementBounds :
    let U := upperRecords L C P records
    let sides := Repair.ChosenMiddle.sideInputs L.weil (localEstimates L C P) (middleGrams L C P)
    let I := U.toPrefix (hMR := L.moving) (hFour := L.four) Repair.ChosenMiddle.prices
    Repair.MiddleComplementBounds (Repair.refinementOfMiddle I
      (Repair.signedMiddleRefinements (hMR := L.moving) (hFour := L.four) U sides)) LedgerInputs.publishedChannels :=
  let w := L.weil
  let f := L.four
  let A := localEstimates L C P
  let U := upperRecords L C P records
  let grams := middleGrams L C P
  let sides := Repair.ChosenMiddle.sideInputs w A grams
  let pref := U.toPrefix (hMR := L.moving) (hFour := f) Repair.ChosenMiddle.prices
  let prices := Repair.ChosenMiddle.comparisonBudgets_of_fold (hMR := L.moving) (hFour := f) U anchor
    (Repair.ChosenMiddle.comparisonFolds w A)
  let middle := Repair.ChosenMiddle.ComparisonBudgets.toSignedMiddleBudgets U grams anchor prices
  (Repair.SignedMiddleBudgets.toFixedMiddleBudgets U sides middle).toMiddleComplementBounds pref

/-- The physical first-stage, comparison and mean laws in the combined estimate. -/
noncomputable def physicalRecords :=
  let H := (complementBounds L C P anchor records).toPrefixBounds.toComplementBounds
  let S := Repair.summability H
  withAtomPrices (Repair.physical H S) (Repair.atomPrices H S)

/-- The single comparison-and-mean inequality with its joint price. Its
four energies are evaluated on the same physical records. -/
def JointComparison (price : ℚ) : Prop :=
  JointBound (physicalRecords L C P anchor records).toData (price : ℝ)

/-- A sufficient split estimate. The three separately verified middle prices
and the remaining signed coefficient close at the same selected laws. -/
def SignedComparison : Prop :=
  let U := upperRecords L C P records
  let grams := middleGrams L C P
  let sides := Repair.ChosenMiddle.sideInputs L.weil (localEstimates L C P) grams
  let complement := (complementBounds L C P anchor records).toPrefixBounds.toComplementBounds
  let H := Repair.transferSingletonBounds U grams (Repair.blockRefinement_middle
    (Repair.signedMiddleRefinements (hMR := L.moving) (hFour := L.four) U sides)) complement
  Repair.SingletonPricedComparison U grams H (Repair.minimumComparisonRates L.weil) (signedBudget : ℝ)

/-- Close directly from the combined physical inequality. All sharp-stage
and product-envelope energy bounds are provided by the formalization. -/
theorem bounds_at_joint_price (price : ℚ) (close : let l := LedgerInputs.ledger LedgerInputs.publishedChannels
    Comparison.jointTheta 6 l.L₀ l.J (wrapCost l) (price : ℝ) < 1)
    (joint : JointComparison L C P anchor records price) :
    Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) := by
  let U := upperRecords L C P records
  let W := localEstimates L C P
  let sides := Repair.ChosenMiddle.sideInputs L.weil W (middleGrams L C P)
  let pref := U.toPrefix (hMR := L.moving) (hFour := L.four) Repair.ChosenMiddle.prices
  let R := Repair.signedMiddleRefinements (hMR := L.moving) (hFour := L.four) U sides
  let b := complementBounds L C P anchor records
  let H := b.toPrefixBounds.toComplementBounds
  let F := physicalRecords L C P anchor records
  obtain ⟨fixed,uniform⟩ := Repair.production_all_product_energies U sides (Repair.blockRefinement_middle R) H
  exact bounds_of_selected_joint_price L.weil L.moving L.four W pref (Repair.refinementOfMiddle pref R)
    b L.progression anchor (price : ℝ) close (jointAllocation_of_jointBound joint)
    (F.sharpFibreModels_of_children (ThetaOne.paperAtomMap_paperBlockOf_surjective PaperNumbers.paperCell) F.sharpSquareComparison)
    (F.fixedTerms_iff_product.mpr fixed) (F.uniformTerms_iff_product.mpr uniform)

/-- The published exponents at the exact Table 13 price with the two
partition charges displayed. This allows independent checking of the
induction separately from the numerical proof of the partition charges. -/
theorem bounds_at_table13 (joint : JointComparison L C P anchor records table13JointPrice) :
    Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) :=
  bounds_at_joint_price L C P anchor records table13JointPrice
    (closes_at_table13 _ (LedgerInputs.ledger_bounds LedgerInputs.publishedChannels_enclosed)) joint

end PhysicalFamily

/-- A sufficient set of assumptions for the published exponent and its rounded corollary. -/
theorem bounds (L : Literature) (C : HistoricalCertificates) (P : PrimeEstimates)
    (anchor : StagePrice.AnchorCharges) (records : Repair.MergeLineRecords L.weil (localEstimates L C P))
    (signed : SignedComparison L C P anchor records) :
    Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) := by
  apply bounds_at_partition_charges L.weil L.moving L.four L.ahlgrenOno (MiddleRoot.individualLowerCoherentLayer_verified L.weil L.ahlgrenOno L.four) (upperInputs L C P)
    L.progression anchor (jointBudget : ℝ) (closes _ (LedgerInputs.ledger_bounds LedgerInputs.publishedChannels_enclosed))
  refine ⟨records, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))⟩
  unfold Repair.PublishedMiddlePrice.SignedAtRemainingBudget
  rw [signedBudget_eq]
  apply (Repair.physicalSignedComparison_iff_fixed _ _ _ _ _ _).2
  exact (Repair.fixedSignedComparison_iff_singletonPriced _ _ _ _ _).2 signed

/-- The explicit swap law is sufficient when its symmetric bilinear prices
hold. Its marginals, skew price and ledger have already been proved in Lean. -/
theorem bounds_of_swap (L : Literature) (C : HistoricalCertificates) (P : PrimeEstimates)
    (anchor : StagePrice.AnchorCharges) (swap : Repair.SwapPrices L.weil (localEstimates L C P))
    (signed : SignedComparison L C P anchor swap.toRemaining) :
    Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) :=
  bounds L C P anchor swap.toRemaining signed

end Sarkozy.RecordInduction.Selected.PublishedBound
