module

public import Supplement.SelectedHistogramFirstSevenParts
public import Supplement.SelectedHistogramPart7
public import Supplement.SelectedHistogramPart8

/-! Kernel replay of both histogram weights on physical parts 0 through 8. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay

open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

theorem check_first_nine_parts : checkParts binWeight 0 9 = true :=
  checkParts_succ (checkParts_succ check_first_seven_parts Part7.check_part_7) Part8.check_part_8

theorem check_after_nine_parts : checkParts binWeight 9 26 = true ↔ check binWeight = true := by
  rw [← checkParts_all,show 35 = 9+26 by decide,checkParts_append,check_first_nine_parts,
    Bool.true_and,Nat.zero_add]

theorem histogram_iff_after_nine_parts : HistogramClaim ↔ checkParts binWeight 9 26 = true :=
  Sarkozy.RecordInduction.Selected.StagePrice.HistLogs.histogram_iff.trans check_after_nine_parts.symm

end Sarkozy.PaperNumbers.HistogramReplay
