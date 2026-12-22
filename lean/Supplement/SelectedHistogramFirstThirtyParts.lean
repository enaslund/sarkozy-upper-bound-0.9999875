module

public import Supplement.SelectedHistogramFirstTwentyNineParts
public import Supplement.SelectedHistogramPart29

/-! Both integer weights and all greedy steps through physical part 29. -/
@[expose] public section
namespace Sarkozy.PaperNumbers.HistogramReplay
open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

theorem check_first_thirty_parts : checkParts binWeight 0 30 = true :=
  checkParts_succ check_first_twenty_nine_parts Part29.check_part_29

theorem check_after_thirty_parts : checkParts binWeight 30 5 = true ↔ check binWeight = true := by
  rw [← checkParts_all, show 35 = 30 + 5 by decide, checkParts_append, check_first_thirty_parts,
    Bool.true_and, Nat.zero_add]

end Sarkozy.PaperNumbers.HistogramReplay
