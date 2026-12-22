module

public import Supplement.SelectedHistogramFirstTwentyTwoParts
public import Supplement.SelectedHistogramPart22

/-! Both integer weights and all greedy steps through physical part 22. -/
@[expose] public section
namespace Sarkozy.PaperNumbers.HistogramReplay
open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

theorem check_first_twenty_three_parts : checkParts binWeight 0 23 = true :=
  checkParts_succ check_first_twenty_two_parts Part22.check_part_22

theorem check_after_twenty_three_parts : checkParts binWeight 23 12 = true ↔ check binWeight = true := by
  rw [←checkParts_all,show 35 = 23+12 by decide,checkParts_append,check_first_twenty_three_parts,
    Bool.true_and,Nat.zero_add]

end Sarkozy.PaperNumbers.HistogramReplay
