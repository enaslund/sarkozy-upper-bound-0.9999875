module

public import Supplement.SelectedHistogramFirstFiveParts
public import Supplement.SelectedHistogramPart5
public import Supplement.SelectedHistogramPart6

/-! Kernel replay of both histogram weights on physical parts 0 through 6. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay

open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

theorem check_first_seven_parts : checkParts binWeight 0 7 = true :=
  checkParts_succ (checkParts_succ check_first_five_parts Part5.check_part_5) Part6.check_part_6

theorem check_after_seven_parts : checkParts binWeight 7 28 = true ↔ check binWeight = true := by
  rw [← checkParts_all,show 35 = 7+28 by decide,checkParts_append,check_first_seven_parts,
    Bool.true_and,Nat.zero_add]

theorem histogram_iff_after_seven_parts : HistogramClaim ↔ checkParts binWeight 7 28 = true :=
  Sarkozy.RecordInduction.Selected.StagePrice.HistLogs.histogram_iff.trans check_after_seven_parts.symm

end Sarkozy.PaperNumbers.HistogramReplay
