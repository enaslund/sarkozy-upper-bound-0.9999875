module

public import Supplement.PhysicalUpperLineDensePrimePrices

/-! Trace each chosen LR/RL law through the upper-record constructors to the
emitted probability measure used by the physical comparison. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair

open Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperComparison Sarkozy.RecordInduction.UpperRepair
open Sarkozy.HsumProof Sarkozy.Labellings Sarkozy.ComparisonLawPaper
open Sarkozy.CancellationSteps Sarkozy.MainTarget Sarkozy.BlockAnchor Sarkozy.FirstStagePaper

variable {w : Target.Weil} {A : LocalInputs}

noncomputable abbrev MergeLineRecords.completed (O : MergeLineRecords w A) (four : Target.FourCycle) :=
  ((((O.toRemaining four).toLine four).toOutside four).toOther four).toUpperRecordInputs

theorem MergeLineRecords.emitted (O : MergeLineRecords w A) (four : Target.FourCycle) (b : UpperPrice.UpperBlock)
    (s : Bool) (ht : mergeLineRemaining (LineSwap.state s) = true) (φ : pattern (LineSwap.state s))
    (hc : upperFate (ordinary _ φ) = .changed) :
    ((O.completed four).upper b).newLaw (ordinary (LineSwap.state s) φ) =
      emit (O.layer b _ ht φ hc).law (upEmission ((LineSwap.state s).1.pat φ.1) ((LineSwap.state s).2.pat φ.2)) := by
  change (if h : upperFate (ordinary _ φ) = .changed then _ else _) = _
  rw [dite_eq_left hc]
  cases s <;> rfl

theorem DenseRecords.records_emitted {D : DenseRecords.Corrections w A} (forms : DenseRecords.Prices D)
    (four : Target.FourCycle) (b : UpperPrice.UpperBlock) (s : Bool)
    (ht : mergeLineRemaining (LineSwap.state s) = true) (φ : pattern (LineSwap.state s))
    (hc : upperFate (ordinary _ φ) = .changed) :
    (((DenseRecords.records D forms).completed four).upper b).newLaw (ordinary (LineSwap.state s) φ) =
      emit (DenseRecords.law D b s φ hc).law (upEmission ((LineSwap.state s).1.pat φ.1) ((LineSwap.state s).2.pat φ.2)) := by
  rw [MergeLineRecords.emitted _ four b s ht φ hc, DenseRecords.records_law]

theorem SwapPrices.toRemaining_emitted (H : SwapPrices w A) (four : Target.FourCycle)
    (b : UpperPrice.UpperBlock) (s : Bool) (ht : mergeLineRemaining (LineSwap.state s) = true)
    (φ : pattern (LineSwap.state s)) (hc : upperFate (ordinary _ φ) = .changed) :
    ((H.toRemaining.completed four).upper b).newLaw (ordinary (LineSwap.state s) φ) =
      emit (LineSwap.layer _ (upperNe w (upperConfig A b)) φ).law
        (upEmission ((LineSwap.state s).1.pat φ.1) ((LineSwap.state s).2.pat φ.2)) := by
  rw [MergeLineRecords.emitted _ four b s ht φ hc, SwapPrices.toRemaining_law]

end Sarkozy.RecordInduction.Selected.Repair
