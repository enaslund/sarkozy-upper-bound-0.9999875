module

public import Supplement.SelectedHistogramFirstNineParts
public import Supplement.SelectedHistogramPart9

/-! Kernel replay of both histogram weights on physical parts 0 through 9. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay

open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

theorem check_first_ten_parts : checkParts binWeight 0 10 = true :=
  checkParts_succ check_first_nine_parts Part9.check_part_9

theorem check_after_ten_parts : checkParts binWeight 10 25 = true ↔ check binWeight = true := by
  rw [← checkParts_all,show 35 = 10+25 by decide,checkParts_append,check_first_ten_parts,
    Bool.true_and,Nat.zero_add]

theorem histogram_iff_after_ten_parts : HistogramClaim ↔ checkParts binWeight 10 25 = true :=
  Sarkozy.RecordInduction.Selected.StagePrice.HistLogs.histogram_iff.trans check_after_ten_parts.symm

end Sarkozy.PaperNumbers.HistogramReplay
