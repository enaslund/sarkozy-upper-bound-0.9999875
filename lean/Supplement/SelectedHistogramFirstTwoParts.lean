module

public import Supplement.SelectedHistogramPartZero
public import Supplement.SelectedHistogramPartOne

/-! The first two physical parts have exact histogram receipts. The remaining
selected histogram comparison runs over parts 2 through 34. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay

open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

theorem check_first_two_parts : checkParts binWeight 0 2 = true := by
  rw [show 2 = 1+1 by decide,checkParts_append,PartZero.check_part_zero,Nat.zero_add,
    PartOne.check_part_one,Bool.and_true]

theorem check_after_two_parts : checkParts binWeight 2 33 = true ↔ check binWeight = true := by
  rw [← checkParts_all,show 35 = 2+33 by decide,checkParts_append,check_first_two_parts,
    Bool.true_and,Nat.zero_add]

theorem histogram_iff_after_two_parts : HistogramClaim ↔ checkParts binWeight 2 33 = true :=
  Sarkozy.RecordInduction.Selected.StagePrice.HistLogs.histogram_iff.trans check_after_two_parts.symm

end Sarkozy.PaperNumbers.HistogramReplay
