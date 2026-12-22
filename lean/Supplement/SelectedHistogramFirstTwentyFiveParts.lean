module

public import Supplement.SelectedHistogramFirstTwentyFourParts
public import Supplement.SelectedHistogramPart24

/-! Both integer weights and all greedy steps through physical part 24. -/
@[expose] public section
namespace Sarkozy.PaperNumbers.HistogramReplay
open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

theorem check_first_twenty_five_parts : checkParts binWeight 0 25 = true :=
  checkParts_succ check_first_twenty_four_parts Part24.check_part_24

theorem check_after_twenty_five_parts : checkParts binWeight 25 10 = true ↔ check binWeight = true := by
  rw [←checkParts_all,show 35 = 25+10 by decide,checkParts_append,check_first_twenty_five_parts,
    Bool.true_and,Nat.zero_add]

end Sarkozy.PaperNumbers.HistogramReplay
