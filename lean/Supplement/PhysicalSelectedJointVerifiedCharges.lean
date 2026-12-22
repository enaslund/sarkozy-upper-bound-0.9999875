module

public import Supplement.PhysicalSelectedJointChargeRows
public import Supplement.PhysicalSelectedJointPublishedPrice
public import Supplement.SelectedStageRepricing
public import Supplement.SelectedStageScalar

/-! Evaluate the actual normalized arm, invariant and generic charges from
the same 33 middle pieces as the selected prime partition. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.PublishedMiddlePrice
open Finset StagePrice

private inductive Charge | arm | invariant | generic
private def quadratic : Charge → Fin 33 → ℚ
  | .arm => arm2 | .invariant => inv2 | .generic => 0
private def cubic : Charge → Fin 33 → ℚ
  | .arm => 0 | .invariant => inv3 | .generic => gen3
private def limit : Charge → ℚ | .arm => x | .invariant => v | .generic => g

private def term (c : Charge) (i : Fin 33) : ℚ :=
  (quadratic c i*cap2 i + cubic c i*cap3 i)*StagePrice.normalize i*reprice

-- Rounding before summation keeps denominators small. Even 33 upward
-- roundings at this precision are below the narrowest charge margin.
private def rounded (c : Charge) (i : Fin 33) : ℕ := ⌈10^18*term c i⌉₊

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
private theorem rounded_sum (c : Charge) :
    ((∑ i, rounded c i : ℕ) : ℚ) / 10^18 ≤ limit c := by
  cases c <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
private theorem signs (c : Charge) : ∀ i, 0 ≤ quadratic c i ∧ 0 ≤ cubic c i := by
  cases c <;> decide +kernel

private theorem term_sum (c : Charge) : ∑ i, term c i ≤ limit c := by
  apply le_trans _ (rounded_sum c)
  rw [Nat.cast_sum, sum_div]
  refine sum_le_sum fun i _ => (le_div_iff₀ (by norm_num : (0 : ℚ) < 10^18)).mpr ?_
  simpa only [rounded, mul_comm (term c i)] using Nat.le_ceil (10^18 * term c i)

private theorem piece_total (A : AnchorCharges) (c : Charge) :
    StageCharges.total (fun i => (quadratic c i : ℝ)) (fun i => (cubic c i : ℝ)) ≤ (limit c : ℝ) := by
  have hp : 0 ≤ (reprice : ℝ) := by norm_num [reprice]
  apply le_trans _ (show (∑ i, (term c i : ℝ)) ≤ (limit c : ℝ) by exact_mod_cast term_sum c)
  unfold StageCharges.total
  apply sum_le_sum
  intro i _
  have hN : 0 ≤ (StagePrice.normalize i : ℝ) := by exact_mod_cast (pieceChecks i).2.2.2.2.1
  have h2 := (charge_bound 2 i reprice_le).trans (mul_le_mul_of_nonneg_left (A.two i) (mul_nonneg hN hp))
  have h3 := (charge_bound 3 i reprice_le).trans (mul_le_mul_of_nonneg_left (A.three i) (mul_nonneg hN hp))
  have hq : 0 ≤ (quadratic c i : ℝ) := by exact_mod_cast (signs c i).1
  have hc : 0 ≤ (cubic c i : ℝ) := by exact_mod_cast (signs c i).2
  apply (add_le_add (mul_le_mul_of_nonneg_left h2 hq) (mul_le_mul_of_nonneg_left h3 hc)).trans_eq
  simp only [term, Rat.cast_mul, Rat.cast_add]
  ring

/-- The selected prime-partition charges imply all three bounds on the
physical middle totals at the published evaluation point. -/
theorem verified_charges (w : Target.Weil) (A : AnchorCharges) :
    (physicalMiddleTotals w).1 ≤ (x : ℝ) ∧ (physicalMiddleTotals w).2.1 ≤ (v : ℝ) ∧
    (physicalMiddleTotals w).2.2 ≤ (g : ℝ) := by
  obtain ⟨hx, hv, hg⟩ := charge_totals_le w
  have zeroFn : (0 : Fin 33 → ℝ) = (fun _ => (0 : ℝ)) := funext fun i => Pi.zero_apply i
  refine ⟨hx.trans ?_, hv.trans (piece_total A .invariant), hg.trans ?_⟩
  · rw [zeroFn]
    simpa only [quadratic, cubic, limit, Pi.zero_apply, Rat.cast_zero] using piece_total A .arm
  · rw [zeroFn]
    simpa only [quadratic, cubic, limit, Pi.zero_apply, Rat.cast_zero] using piece_total A .generic

theorem verified_physical_completion (w : Target.Weil) (A : AnchorCharges) {free h : ℝ}
    (hfree : free + 2303106471/100000000 ≤ 64*h) :
    PhysicalScalarCompletion (minimumComparisonRates w) free h := by
  obtain ⟨hx, hv, hg⟩ := verified_charges w A
  exact physical_completion w hx hv hg hfree

open ChosenMiddle

/-- The signed comparison at an explicit coefficient of the physical energy. -/
def SignedAtPrice {w : Target.Weil} {m : Target.MovingRoot} {f : Target.FourCycle}
    {A : LocalInputs} (U : UpperRecordInputs w A) (grams : FoldGrams w A) {d : LedgerInputs.Channel → ℝ}
    (K : ComplementBounds (prefixOnly (blockRefinement (refinementOfMiddle
      (U.toPrefix (hMR := m) (hFour := f) prices)
      (signedMiddleRefinements (hMR := m) (hFour := f) U (sideInputs w A grams))))) d)
    (spectral : Bool) (free : ℝ) : Prop :=
  PhysicalSignedComparison U grams
    (transferSingletonBounds U grams (blockRefinement_middle
      (signedMiddleRefinements (hMR := m) (hFour := f) U (sideInputs w A grams))) K)
    spectral (minimumComparisonRates w) free

/-- The remaining signed comparison after deducting the checked middle price. -/
def SignedAtRemainingBudget {w : Target.Weil} {m : Target.MovingRoot} {f : Target.FourCycle}
    {A : LocalInputs} (U : UpperRecordInputs w A) (grams : FoldGrams w A) {d : LedgerInputs.Channel → ℝ}
    (K : ComplementBounds (prefixOnly (blockRefinement (refinementOfMiddle
      (U.toPrefix (hMR := m) (hFour := f) prices)
      (signedMiddleRefinements (hMR := m) (hFour := f) U (sideInputs w A grams))))) d)
    (spectral : Bool) (h : ℝ) : Prop :=
  SignedAtPrice U grams K spectral (64*h-2303106471/100000000)

/-- The signed remainder is the only physical comparison input in this
allocation once the selected prime partition supplies its anchor charges. -/
theorem separated_of_verified_charges {w : Target.Weil} {m : Target.MovingRoot} {f : Target.FourCycle}
    {A : LocalInputs} (U : UpperRecordInputs w A) (grams : FoldGrams w A) {d : LedgerInputs.Channel → ℝ}
    (K : ComplementBounds (prefixOnly (blockRefinement (refinementOfMiddle
      (U.toPrefix (hMR := m) (hFour := f) prices)
      (signedMiddleRefinements (hMR := m) (hFour := f) U (sideInputs w A grams))))) d)
    {spectral : Bool} (h : ℝ) (charges : AnchorCharges)
    (signed : SignedAtRemainingBudget U grams K spectral h) :
    SeparatedPhysicalBlockBound U grams K spectral h := by
  obtain ⟨hx, hv, hg⟩ := verified_charges w charges
  exact separated_of_signed U grams K h hx hv hg signed

end Sarkozy.RecordInduction.Selected.Repair.PublishedMiddlePrice
