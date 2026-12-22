module

public import Supplement.SelectedHistogramFirstTwentyEightParts
public import Supplement.SelectedHistogramPart28

/-! Both integer weights and all greedy steps through physical part 28. -/
@[expose] public section
namespace Sarkozy.PaperNumbers.HistogramReplay
open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

theorem check_first_twenty_nine_parts : checkParts binWeight 0 29 = true :=
  checkParts_succ check_first_twenty_eight_parts Part28.check_part_28

theorem check_after_twenty_nine_parts : checkParts binWeight 29 6 = true ↔ check binWeight = true := by
  rw [←checkParts_all,show 35 = 29+6 by decide,checkParts_append,check_first_twenty_nine_parts,
    Bool.true_and,Nat.zero_add]

end Sarkozy.PaperNumbers.HistogramReplay
