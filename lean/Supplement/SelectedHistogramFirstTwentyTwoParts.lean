module

public import Supplement.SelectedHistogramFirstTwentyOneParts
public import Supplement.SelectedHistogramPart21

/-! Both integer weights and all greedy steps through physical part 21. -/
@[expose] public section
namespace Sarkozy.PaperNumbers.HistogramReplay
open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

theorem check_first_twenty_two_parts : checkParts binWeight 0 22 = true :=
  checkParts_succ check_first_twenty_one_parts Part21.check_part_21

theorem check_after_twenty_two_parts : checkParts binWeight 22 13 = true ↔ check binWeight = true := by
  rw [←checkParts_all,show 35 = 22+13 by decide,checkParts_append,check_first_twenty_two_parts,
    Bool.true_and,Nat.zero_add]

end Sarkozy.PaperNumbers.HistogramReplay
