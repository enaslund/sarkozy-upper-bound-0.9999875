module

public import Supplement.SelectedHistogramFirstTwentySevenParts
public import Supplement.SelectedHistogramPart27

/-! Both integer weights and all greedy steps through physical part 27. -/
@[expose] public section
namespace Sarkozy.PaperNumbers.HistogramReplay
open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

theorem check_first_twenty_eight_parts : checkParts binWeight 0 28 = true :=
  checkParts_succ check_first_twenty_seven_parts Part27.check_part_27

theorem check_after_twenty_eight_parts : checkParts binWeight 28 7 = true ↔ check binWeight = true := by
  rw [←checkParts_all,show 35 = 28+7 by decide,checkParts_append,check_first_twenty_eight_parts,
    Bool.true_and,Nat.zero_add]

end Sarkozy.PaperNumbers.HistogramReplay
