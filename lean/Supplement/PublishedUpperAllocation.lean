module

public import Supplement.PublishedAssumptions
public import Supplement.SelectedClosingTable13
public import Supplement.PhysicalSelectedFiniteUpperParityCredit
public import Supplement.PhysicalSelectedUnreplacedComparison

/-! A sufficient physical allocation with the finite-upper changes replayed on
the same laws as the cardinality theorem. The Gram conversion uses its checked
outward endpoint. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.PublishedBound

open Filter Sarkozy.Comparison Sarkozy.DensityChain2 BlockClosing
open scoped Topology

/-- Replace the printed Gram allowance by the proved outward bound. -/
def upperAllocationPrice : ℚ := table13JointPrice + (0.0000000708195-0.000000070807)

theorem upperAllocationPrice_eq : upperAllocationPrice = 9410655495803/12800000000000 := by
  norm_num [upperAllocationPrice,table13JointPrice]

/-- The change in the Gram price consumes exactly 1.25 × 10⁻¹¹ of closing margin. -/
theorem upperAllocation_closing_margin (l : PrimitiveLedger) (h : l.Bounds) :
    jointTheta 6 l.L₀ l.J (wrapCost l) (upperAllocationPrice : ℝ) < 1-22898/10^11 := by
  have close := table13_closing_margin l h
  have diff : (upperAllocationPrice : ℝ) - (table13JointPrice : ℝ) = 125/10^13 := by
    norm_num [upperAllocationPrice,table13JointPrice]
  unfold jointTheta at close ⊢
  linarith only [close,diff]

private theorem transportJoint {w : Target.Weil} {m : Target.MovingRoot} {f : Target.FourCycle} {A : LocalInputs}
    {I : Repair.PrefixFamily w m f A} {G R : Repair.Refinement I.toFamily} (eqn : G = R)
    {d : LedgerInputs.Channel → ℝ} (K : Repair.ComplementBounds (Repair.prefixOnly G) d) (price : ℝ)
    (bound : JointBound (Repair.productionData (eqn ▸ K : Repair.ComplementBounds (Repair.prefixOnly R) d)) price) :
    JointBound (Repair.productionData K) price := by
  cases eqn
  exact bound

section PhysicalFamily

variable (L : Literature) (C : HistoricalCertificates) (P : PrimeEstimates)
  (anchor : StagePrice.AnchorCharges) (records : Repair.MergeLineRecords L.weil (localEstimates L C P))

/-- On first counterexamples, price the empty-upper energies and the remaining
signed comparison changes after the proved finite-upper transfer. The first
residual uses 62 copies of the comparison loss. The second uses all 63 and
deducts the proved retained positive words from the two means. Both permit the
same vanishing error and uniform lower-order remainder as the joint theorem. -/
def UpperAllocation : Prop :=
  let U := upperRecords L C P records
  let sides := Repair.ChosenMiddle.sideInputs L.weil (localEstimates L C P) (middleGrams L C P)
  let R := Repair.signedMiddleRefinements (hMR := L.moving) (hFour := L.four) U sides
  let K := (complementBounds L C P anchor records).toPrefixBounds.toComplementBounds
  let H := Repair.transferSingletonBounds U (middleGrams L C P) (Repair.blockRefinement_middle R) K
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ c : ℝ, 0 ≤ c ∧
    Param.AtCounterexamples params (Repair.productionData H).Y fun n B =>
      min (Repair.FiniteUpper.residual H n B) (Repair.FiniteUpper.positiveResidual U sides H n B) ≤
        (64*(upperAllocationPrice : ℝ)-1+ε n)*(Repair.productionData H).Y n B + remainder c n B

/-- The priced allocation implies the joint estimate for exactly the selected
comparison law and its left and right mean laws. -/
theorem jointComparison_of_upper_allocation (h : UpperAllocation L C P anchor records) :
    JointComparison L C P anchor records upperAllocationPrice := by
  let U := upperRecords L C P records
  let grams := middleGrams L C P
  let sides := Repair.ChosenMiddle.sideInputs L.weil (localEstimates L C P) grams
  let R := Repair.signedMiddleRefinements (hMR := L.moving) (hFour := L.four) U sides
  let K := (complementBounds L C P anchor records).toPrefixBounds.toComplementBounds
  let H := Repair.transferSingletonBounds U grams (Repair.blockRefinement_middle R) K
  exact transportJoint (Repair.blockRefinement_middle R) K _
    (Repair.FiniteUpper.jointBound_of_upper_allocation U sides H anchor L.progression _ h)

/-- The published exponent and its rounded corollary from this allocation. -/
theorem bounds_of_upper_allocation (h : UpperAllocation L C P anchor records) :
    Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) :=
  bounds_at_joint_price L C P anchor records upperAllocationPrice
    ((upperAllocation_closing_margin _ (LedgerInputs.ledger_bounds LedgerInputs.publishedChannels_enclosed)).trans (by norm_num))
    (jointComparison_of_upper_allocation L C P anchor records h)

/-- Cardinality for all positive lengths with one constant, conditional on the
exposed upper allocation and the anchored prime and record inputs. -/
theorem cardinality_at_upper_allocation (h : UpperAllocation L C P anchor records) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) →
      Target.SquareDifferenceFree A → (A.card : ℝ) ≤ K * (N : ℝ) ^ (1 - 1814179/141970826000 : ℝ) :=
  (bounds_of_upper_allocation L C P anchor records h).1

/-- The §24a finite-upper route. Its second residual charges the parity-
matched middle background or one additional matching position, for each
nonempty upper word of the two actual means. -/
def UpperParityAllocation : Prop :=
  let U := upperRecords L C P records
  let sides := Repair.ChosenMiddle.sideInputs L.weil (localEstimates L C P) (middleGrams L C P)
  let R := Repair.signedMiddleRefinements (hMR := L.moving) (hFour := L.four) U sides
  let K := (complementBounds L C P anchor records).toPrefixBounds.toComplementBounds
  let H := Repair.transferSingletonBounds U (middleGrams L C P) (Repair.blockRefinement_middle R) K
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ c : ℝ, 0 ≤ c ∧
    Param.AtCounterexamples params (Repair.productionData H).Y fun n B =>
      min (Repair.FiniteUpper.residual H n B) (Repair.FiniteUpper.parityResidual U (middleGrams L C P) H n B) ≤
        (64*(upperAllocationPrice : ℝ)-1+ε n)*(Repair.productionData H).Y n B + remainder c n B

theorem upperAllocation_of_upper_parity (h : UpperParityAllocation L C P anchor records) :
    UpperAllocation L C P anchor records := by
  let U := upperRecords L C P records
  let grams := middleGrams L C P
  let sides := Repair.ChosenMiddle.sideInputs L.weil (localEstimates L C P) grams
  let R := Repair.signedMiddleRefinements (hMR := L.moving) (hFour := L.four) U sides
  let K := (complementBounds L C P anchor records).toPrefixBounds.toComplementBounds
  let H := Repair.transferSingletonBounds U grams (Repair.blockRefinement_middle R) K
  obtain ⟨ε,he,c,hc,h⟩ := h
  refine ⟨ε,he,c,hc,?_⟩
  filter_upwards [h] with n hn
  intro X hX hind B hB hY
  exact (min_le_min le_rfl (Repair.FiniteUpper.positiveResidual_le_parityResidual U grams H n B)).trans
    (hn X hX hind B hB hY)

/-- A single cardinality constant suffices when the remaining parity-resolved
signed series has the stated outward price on first counterexamples. -/
theorem cardinality_at_upper_parity (h : UpperParityAllocation L C P anchor records) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (N : ℤ) →
      Target.SquareDifferenceFree A → (A.card : ℝ) ≤ K * (N : ℝ) ^ (1 - 1814179/141970826000 : ℝ) :=
  cardinality_at_upper_allocation L C P anchor records (upperAllocation_of_upper_parity L C P anchor records h)

end PhysicalFamily
end Sarkozy.RecordInduction.Selected.PublishedBound
