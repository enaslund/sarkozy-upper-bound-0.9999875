module

public import Supplement.PublishedAssumptions
public import Supplement.PhysicalUpperLineDenseLRPrices
public import Supplement.PublishedLinePrices
public import Supplement.PublishedUpperWordCredit
public import Supplement.PhysicalUpperLineDenseSelectedCorrection
public import Supplement.SelectedHistogramComplete
public import Supplement.SelectedUpperRowLiterature

/-! The conditional cardinality theorem on the actual selected prime partition. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.PublishedBound

/-- Both anchor charges on each of the 33 middle pieces, from the published
progression estimate and the checked histogram of the actual greedy blocks. -/
theorem partition (progression : Target.BMOR) : StagePrice.AnchorCharges :=
  StagePrice.anchorCharges_of_partition progression PaperNumbers.HistogramReplay.physical_histogram
    StagePrice.Cells.certified

/-- The printed upper row prices on the full selected partition follow from
the literature inputs. In particular, every positive ordinary L middle label
satisfies its band’s folded-marginal bound. -/
theorem primeEstimates (L : Literature) : PrimeEstimates :=
  ⟨fun k => UpperPrime.JointRows.MiddleRange.rows_of_literature k L.weil L.moving⟩

/-- The two published exponents, with the partition supplied by Lean. -/
theorem bounds_on_selected_primes (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates)
    (records : Repair.MergeLineRecords L.weil (localEstimates L certs primes))
    (signed : SignedComparison L certs primes (partition L.progression) records) :
    Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) :=
  bounds L certs primes (partition L.progression) records signed

/-- The combined physical comparison-and-mean bound at the printed Table 13
price suffices. This retains every offset in the paper's joint allocation. -/
theorem bounds_of_table13 (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates)
    (records : Repair.MergeLineRecords L.weil (localEstimates L certs primes))
    (joint : JointComparison L certs primes (partition L.progression) records table13JointPrice) :
    Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) :=
  bounds_at_table13 L certs primes (partition L.progression) records joint

/-- The cardinality statement with the manuscript's combined Table 13 estimate
on the actual selected family. All five arguments are displayed explicitly. -/
theorem cardinality (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates)
    (records : Repair.MergeLineRecords L.weil (localEstimates L certs primes))
    (joint : JointComparison L certs primes (partition L.progression) records table13JointPrice) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) →
      Target.SquareDifferenceFree A → (A.card : ℝ) ≤ C * (N : ℝ) ^ (1 - 1814179/141970826000 : ℝ) :=
  (bounds_of_table13 L certs primes records joint).1

/-- The same cardinality conclusion using the explicit residual after pairing
the finite-upper comparison changes with the two physical means. -/
theorem cardinality_of_upper_allocation (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates)
    (records : Repair.MergeLineRecords L.weil (localEstimates L certs primes))
    (allocation : UpperAllocation L certs primes (partition L.progression) records) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) →
      Target.SquareDifferenceFree A → (A.card : ℝ) ≤ C * (N : ℝ) ^ (1 - 1814179/141970826000 : ℝ) :=
  cardinality_at_upper_allocation L certs primes (partition L.progression) records allocation

/-- The selected-prime cardinality bound after the §24a upper and middle
parity allocation, with its Gram conversion certified at the outward price. -/
theorem cardinality_of_upper_parity (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates)
    (records : Repair.MergeLineRecords L.weil (localEstimates L certs primes))
    (allocation : UpperParityAllocation L certs primes (partition L.progression) records) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) →
      Target.SquareDifferenceFree A → (A.card : ℝ) ≤ C * (N : ℝ) ^ (1 - 1814179/141970826000 : ℝ) :=
  cardinality_at_upper_parity L certs primes (partition L.progression) records allocation

/-- The split-price route, with one constant for all lengths and sets. -/
theorem cardinality_of_signed (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates)
    (records : Repair.MergeLineRecords L.weil (localEstimates L certs primes))
    (signed : SignedComparison L certs primes (partition L.progression) records) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) →
      Target.SquareDifferenceFree A → (A.card : ℝ) ≤ C * (N : ℝ) ^ (1 - 1814179/141970826000 : ℝ) :=
  (bounds_on_selected_primes L certs primes records signed).1

/-- A fixed-law alternative. The symmetric bilinear estimate on the explicit
swap and the signed comparison for that very law are sufficient. -/
theorem bounds_on_swap (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates)
    (swap : Repair.SwapPrices L.weil (localEstimates L certs primes))
    (signed : SignedComparison L certs primes (partition L.progression) swap.toRemaining) :
    Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) :=
  bounds_on_selected_primes L certs primes swap.toRemaining signed

/-- The manuscript's fixed LE/EL mixture weights give a second sufficient
route. The five uncorrected prime pairs must satisfy the repair estimates,
and both forms of the resulting block law must meet their per-record shares. -/
theorem bounds_on_dense (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates)
    (D : Repair.DenseRecords.Corrections L.weil (localEstimates L certs primes))
    (forms : Repair.DenseRecords.Prices D)
    (signed : SignedComparison L certs primes (partition L.progression) (Repair.DenseRecords.records D forms)) :
    Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) :=
  bounds_on_selected_primes L certs primes (Repair.DenseRecords.records D forms) signed

/-- A fixed-law test on individual primes for the combined Table 13 route. -/
theorem bounds_of_dense_prime_prices (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates)
    (D : Repair.DenseRecords.Corrections L.weil (localEstimates L certs primes))
    (forms : Repair.DenseRecords.PrimePrices D)
    (joint : JointComparison L certs primes (partition L.progression) (Repair.DenseRecords.records D forms.block) table13JointPrice) :
    Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) :=
  bounds_of_table13 L certs primes (Repair.DenseRecords.records D forms.block) joint

/-- The same fixed-law conclusion from only the old centered radius and the
two signed prime changes. Lean derives the full corrected radius. -/
theorem bounds_of_signed_prime_prices (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates)
    (D : Repair.DenseRecords.Corrections L.weil (localEstimates L certs primes))
    (forms : Repair.DenseRecords.SignedPrimePrices D)
    (joint : JointComparison L certs primes (partition L.progression)
      (Repair.DenseRecords.records D forms.prime.block) table13JointPrice) :
    Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) :=
  bounds_of_dense_prime_prices L certs primes D forms.prime joint

/-- Four signed singleton changes on the two physical representative laws imply
the eight LR/RL block prices. The printed joint energy test uses those same laws. -/
theorem bounds_of_corrected_forms (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates)
    (D : Repair.DenseRecords.Corrections L.weil (localEstimates L certs primes))
    (forms : Repair.DenseRecords.CorrectedForms D)
    (joint : JointComparison L certs primes (partition L.progression)
      (Repair.DenseRecords.records D forms.block) table13JointPrice) :
    Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) :=
  bounds_of_table13 L certs primes (Repair.DenseRecords.records D forms.block) joint

/-- The printed Table 13 comparison on the constructed dense laws implies both
exponents. Only the four signed singleton estimates on those laws are needed
to price all eight LR/RL records. -/
theorem bounds_of_four_forms (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates)
    (forms : Repair.DenseRecords.CorrectedForms (fixedCorrections L certs primes))
    (joint : JointComparison L certs primes (partition L.progression)
    (Repair.DenseRecords.records (fixedCorrections L certs primes) forms.block) table13JointPrice) :
    Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) :=
  bounds_at_four_forms L certs primes (partition L.progression) forms joint

/-- The published cardinality bound for the fixed dense construction.
Every raw correction and every choice of replacement law is supplied. -/
theorem cardinality_of_four_forms (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates)
    (forms : Repair.DenseRecords.CorrectedForms (fixedCorrections L certs primes))
    (joint : JointComparison L certs primes (partition L.progression)
    (Repair.DenseRecords.records (fixedCorrections L certs primes) forms.block) table13JointPrice) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) →
      Target.SquareDifferenceFree A → (A.card : ℝ) ≤ C * (N : ℝ) ^ (1 - 1814179/141970826000 : ℝ) :=
  (bounds_of_four_forms L certs primes forms joint).1

/-- Both published exponents with the histogram, the corrected laws and their
high-prime singleton prices supplied by Lean. -/
theorem bounds_of_remaining_forms (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates)
    (forms : Repair.DenseRecords.LowerCorrectedForms (fixedCorrections L certs primes))
    (joint : JointComparison L certs primes (partition L.progression)
      (recordsOfRemainingForms L certs primes forms) table13JointPrice) :
    Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) :=
  bounds_at_remaining_forms L certs primes (partition L.progression) forms joint

/-- Cardinality on the full prime partition with the four signed changes
assumed only on their remaining range. -/
theorem cardinality_of_remaining_forms (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates)
    (forms : Repair.DenseRecords.LowerCorrectedForms (fixedCorrections L certs primes))
    (joint : JointComparison L certs primes (partition L.progression)
      (recordsOfRemainingForms L certs primes forms) table13JointPrice) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) →
      Target.SquareDifferenceFree A → (A.card : ℝ) ≤ C * (N : ℝ) ^ (1 - 1814179/141970826000 : ℝ) :=
  (bounds_of_remaining_forms L certs primes forms joint).1

/-- The remaining signed prices apply to the explicit marginal-corrected laws
constructed for the selected prime blocks. -/
abbrev RemainingSignedPrices (L : Literature) (certs : HistoricalCertificates) :=
  Repair.DenseRecords.LowerCorrectedForms (fixedCorrections L certs (primeEstimates L))

/-- The four-energy comparison at the printed Table 13 price, on the same
physical laws whose local signed estimates were supplied. -/
abbrev FirstFailureComparison (L : Literature) (certs : HistoricalCertificates)
    (forms : RemainingSignedPrices L certs) :=
  JointComparison L certs (primeEstimates L) (partition L.progression)
    (recordsOfRemainingForms L certs (primeEstimates L) forms) table13JointPrice

/-- The published exponent and its decimal corollary with every ordinary
and reserved upper row proved from the literature. -/
theorem bounds_of_physical_estimates (L : Literature) (certs : HistoricalCertificates)
    (forms : RemainingSignedPrices L certs) (joint : FirstFailureComparison L certs forms) :
    Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) :=
  bounds_of_remaining_forms L certs (primeEstimates L) forms joint

/-- The selected-prime cardinality bound at the exact paper exponent.
The premises are the literature results, the two historical replays, the
remaining signed prices, and the same-law first-failure comparison. -/
theorem cardinality_of_physical_estimates (L : Literature) (certs : HistoricalCertificates)
    (forms : RemainingSignedPrices L certs) (joint : FirstFailureComparison L certs forms) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) →
      Target.SquareDifferenceFree A → (A.card : ℝ) ≤ C * (N : ℝ) ^ (1 - 1814179/141970826000 : ℝ) :=
  (bounds_of_physical_estimates L certs forms joint).1

/-- Use both signs of the bracket on each physical upper word before summing
the comparison energy at the printed Table 13 price. -/
theorem cardinality_of_upper_words (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates)
    (records : Repair.MergeLineRecords L.weil (localEstimates L certs primes))
    (words : UpperWordAllocation L certs primes (partition L.progression) records table13JointPrice) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) →
      Target.SquareDifferenceFree A → (A.card : ℝ) ≤ C * (N : ℝ) ^ (1 - 1814179/141970826000 : ℝ) :=
  cardinality_at_upper_word L certs primes (partition L.progression) records words

/-- A fixed numerical sufficient test on each of the five raw components,
followed by the four signed corrected forms and the comparison on those laws. -/
theorem bounds_of_raw_tests (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates)
    (tests : Repair.DenseRecords.RawTests L.weil (localEstimates L certs primes))
    (forms : Repair.DenseRecords.CorrectedForms tests.corrections)
    (joint : JointComparison L certs primes (partition L.progression)
      (Repair.DenseRecords.records tests.corrections forms.block) table13JointPrice) :
    Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) :=
  bounds_of_corrected_forms L certs primes tests.corrections forms joint

/-- On each raw component, check the two marginal ratios and a two-step mass
bound on disjoint right-hand labels. This gives a sufficient pointwise version of
every raw correction used in the four signed tests. -/
theorem bounds_of_pointwise_tests (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates)
    (tests : Repair.DenseRecords.PointwiseRawTests L.weil (localEstimates L certs primes))
    (forms : Repair.DenseRecords.CorrectedForms tests.toRawTests.corrections)
    (joint : JointComparison L certs primes (partition L.progression)
      (Repair.DenseRecords.records tests.toRawTests.corrections forms.block) table13JointPrice) :
    Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) :=
  bounds_of_raw_tests L certs primes tests.toRawTests forms joint

/-- The selected prime partition and the four singleton changes also suffice
when the comparison is supplied by its signed parity allocation. -/
theorem cardinality_of_corrected_forms (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates)
    (D : Repair.DenseRecords.Corrections L.weil (localEstimates L certs primes))
    (forms : Repair.DenseRecords.CorrectedForms D)
    (allocation : UpperParityAllocation L certs primes (partition L.progression)
      (Repair.DenseRecords.records D forms.block)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) →
      Target.SquareDifferenceFree A → (A.card : ℝ) ≤ C * (N : ℝ) ^ (1 - 1814179/141970826000 : ℝ) :=
  cardinality_at_corrected_forms L certs primes (partition L.progression) D forms allocation

/-- Two signed estimates for the single LR orientation below the cutoff.
RL at every selected prime and LR above the cutoff are theorems. -/
abbrev RemainingLRPrices (L : Literature) (certs : HistoricalCertificates) :=
  Repair.DenseRecords.RemainingLRForms (fixedCorrections L certs (primeEstimates L))

theorem signedPrices_of_lr (L : Literature) (certs : HistoricalCertificates)
    (lr : RemainingLRPrices L certs) : RemainingSignedPrices L certs :=
  (Repair.DenseRecords.lowerCorrectedForms_iff _).2 ((Repair.DenseRecords.remainingLRForms_iff _).1 lr)

/-- The exact exponent and its decimal corollary using only two local LR prices. -/
theorem bounds_of_lr_prices (L : Literature) (certs : HistoricalCertificates)
    (lr : RemainingLRPrices L certs)
    (joint : FirstFailureComparison L certs (signedPrices_of_lr L certs lr)) :
    Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) :=
  bounds_of_physical_estimates L certs (signedPrices_of_lr L certs lr) joint

theorem cardinality_of_lr_prices (L : Literature) (certs : HistoricalCertificates)
    (lr : RemainingLRPrices L certs)
    (joint : FirstFailureComparison L certs (signedPrices_of_lr L certs lr)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) →
      Target.SquareDifferenceFree A → (A.card : ℝ) ≤ C * (N : ℝ) ^ (1 - 1814179/141970826000 : ℝ) :=
  (bounds_of_lr_prices L certs lr joint).1

/-- Both signs of both orientations on the published marginal-corrected laws. -/
theorem verifiedSignedPrices (L : Literature) (certs : HistoricalCertificates) :
    RemainingSignedPrices L certs :=
  (Repair.DenseRecords.lowerCorrectedForms_iff _).2 (Repair.DenseRecords.correctedForms_proved _)

/-- At a first failure, the first energy, comparison energy, and both means
are evaluated on the verified selected laws. -/
abbrev FirstFailureEnergy (L : Literature) (certs : HistoricalCertificates) :=
  FirstFailureComparison L certs (verifiedSignedPrices L certs)

/-- The published power saving and its decimal corollary from the literature,
the historical certificate intervals and the joint first-failure energy bound. -/
theorem bounds_of_first_failure (L : Literature) (certs : HistoricalCertificates)
    (joint : FirstFailureEnergy L certs) :
    Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) :=
  bounds_of_physical_estimates L certs (verifiedSignedPrices L certs) joint

/-- One constant for all square-difference-free sets in integer intervals. -/
theorem cardinality_of_first_failure (L : Literature) (certs : HistoricalCertificates)
    (joint : FirstFailureEnergy L certs) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) →
      Target.SquareDifferenceFree A → (A.card : ℝ) ≤ C * (N : ℝ) ^ (1 - 1814179/141970826000 : ℝ) :=
  (bounds_of_first_failure L certs joint).1

end Sarkozy.RecordInduction.Selected.PublishedBound
