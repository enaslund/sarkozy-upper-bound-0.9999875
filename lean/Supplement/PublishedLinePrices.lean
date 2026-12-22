module

public import Supplement.PhysicalUpperLineSignedChanges
public import Supplement.PublishedUpperAllocation
public import Supplement.PhysicalUpperLineDenseSelectedCorrection
public import Supplement.PhysicalUpperLineDenseHighPrices

/-! The published cardinality bound from the four corrected LR/RL prime
forms and the physical parity allocation for their selected laws. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.PublishedBound

/-- All corrections on the dense LR/RL laws are determined from the local inputs. -/
noncomputable abbrev fixedCorrections (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates) :=
  Repair.DenseRecords.selectedCorrections L.weil (localEstimates L certs primes)

/-- Both exponents with the two anchor charges exposed for independent proof export.
The selected histogram supplies these charges in the full cardinality theorem. -/
theorem bounds_at_four_forms (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates)
    (anchor : StagePrice.AnchorCharges)
    (forms : Repair.DenseRecords.CorrectedForms (fixedCorrections L certs primes))
    (joint : JointComparison L certs primes anchor
      (Repair.DenseRecords.records (fixedCorrections L certs primes) forms.block) table13JointPrice) :
    Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) :=
  bounds_at_table13 L certs primes anchor (Repair.DenseRecords.records (fixedCorrections L certs primes) forms.block) joint

/-- The records on which the joint energy is evaluated. The prices on the
higher primes are supplied by the corrected-law estimate. -/
noncomputable abbrev recordsOfRemainingForms (L : Literature) (certs : HistoricalCertificates)
    (primes : PrimeEstimates) (forms : Repair.DenseRecords.LowerCorrectedForms (fixedCorrections L certs primes)) :=
  Repair.DenseRecords.records (fixedCorrections L certs primes)
    ((Repair.DenseRecords.lowerCorrectedForms_iff _).mp forms).block

/-- The two exponent bounds after proving the four singleton prices on the
high-prime range. The full selected partition supplies both anchor charges. -/
theorem bounds_at_remaining_forms (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates)
    (anchor : StagePrice.AnchorCharges)
    (forms : Repair.DenseRecords.LowerCorrectedForms (fixedCorrections L certs primes))
    (joint : JointComparison L certs primes anchor (recordsOfRemainingForms L certs primes forms) table13JointPrice) :
    Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) :=
  bounds_at_four_forms L certs primes anchor ((Repair.DenseRecords.lowerCorrectedForms_iff _).mp forms) joint

/-- The four signed tests are evaluated on two representative physical
mixtures per block. The completed laws supplied by these tests are the same
laws on which the parity allocation must be verified. -/
theorem cardinality_at_corrected_forms (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates)
    (anchor : StagePrice.AnchorCharges) (D : Repair.DenseRecords.Corrections L.weil (localEstimates L certs primes))
    (forms : Repair.DenseRecords.CorrectedForms D)
    (allocation : UpperParityAllocation L certs primes anchor (Repair.DenseRecords.records D forms.block)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) →
      Target.SquareDifferenceFree A → (A.card : ℝ) ≤ C * (N : ℝ) ^ (1 - 1814179/141970826000 : ℝ) :=
  cardinality_at_upper_parity L certs primes anchor (Repair.DenseRecords.records D forms.block) allocation

end Sarkozy.RecordInduction.Selected.PublishedBound
