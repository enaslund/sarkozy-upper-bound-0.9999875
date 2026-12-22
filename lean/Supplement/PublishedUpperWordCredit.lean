module

public import Supplement.PhysicalSelectedFiniteUpperWordCredit
public import Supplement.PublishedAssumptions

/-! The published bound using the absolute comparison on each finite upper
word. The positive comparison mass is credited before summing the words. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.PublishedBound

open Filter Sarkozy.Comparison Sarkozy.DensityChain2 BlockClosing
open scoped Topology

variable (L : Literature) (certs : HistoricalCertificates) (primes : PrimeEstimates)
  (anchor : StagePrice.AnchorCharges) (records : Repair.MergeLineRecords L.weil (localEstimates L certs primes))

/-- Price the empty-upper energies and the nonempty comparison remaining
after the two actual means pay the absolute value of each signed word. -/
def UpperWordAllocation (price : ℚ) : Prop :=
  let H := (complementBounds L certs primes anchor records).toPrefixBounds.toComplementBounds
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ c : ℝ, 0 ≤ c ∧
    Param.AtCounterexamples params (Repair.productionData H).Y fun n B =>
      Repair.FiniteUpper.wordResidual H n B ≤ (64*(price:ℝ)-1+ε n)*(Repair.productionData H).Y n B + remainder c n B

theorem jointComparison_of_upper_word (price : ℚ) (h : UpperWordAllocation L certs primes anchor records price) :
    JointComparison L certs primes anchor records price :=
  Repair.FiniteUpper.jointBound_of_wordResidual
    (complementBounds L certs primes anchor records).toPrefixBounds.toComplementBounds _ h

/-- Cardinality at the printed Table 13 price, with one uniform constant
after the direct signed-word allocation on the selected physical records. -/
theorem cardinality_at_upper_word (h : UpperWordAllocation L certs primes anchor records table13JointPrice) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ B : Finset ℤ, B ⊆ Finset.Icc 1 (N : ℤ) →
      Target.SquareDifferenceFree B → (B.card : ℝ) ≤ C * (N : ℝ) ^ (1 - 1814179/141970826000 : ℝ) :=
  (bounds_at_table13 L certs primes anchor records (jointComparison_of_upper_word L certs primes anchor records _ h)).1

end Sarkozy.RecordInduction.Selected.PublishedBound
