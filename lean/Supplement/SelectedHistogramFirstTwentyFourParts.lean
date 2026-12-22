module

public import Supplement.SelectedHistogramFirstTwentyThreeParts
public import Supplement.SelectedHistogramPart23

/-! Both integer weights and all greedy steps through physical part 23. -/
@[expose] public section
namespace Sarkozy.PaperNumbers.HistogramReplay
open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

theorem check_first_twenty_four_parts : checkParts binWeight 0 24 = true :=
  checkParts_succ check_first_twenty_three_parts Part23.check_part_23

theorem check_after_twenty_four_parts : checkParts binWeight 24 11 = true ↔ check binWeight = true := by
  rw [←checkParts_all,show 35 = 24+11 by decide,checkParts_append,check_first_twenty_four_parts,
    Bool.true_and,Nat.zero_add]

end Sarkozy.PaperNumbers.HistogramReplay
