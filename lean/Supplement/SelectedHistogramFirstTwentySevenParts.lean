module

public import Supplement.SelectedHistogramFirstTwentySixParts
public import Supplement.SelectedHistogramPart26

/-! Both integer weights and all greedy steps through physical part 26. -/
@[expose] public section
namespace Sarkozy.PaperNumbers.HistogramReplay
open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

theorem check_first_twenty_seven_parts : checkParts binWeight 0 27 = true :=
  checkParts_succ check_first_twenty_six_parts Part26.check_part_26

theorem check_after_twenty_seven_parts : checkParts binWeight 27 8 = true ↔ check binWeight = true := by
  rw [←checkParts_all,show 35 = 27+8 by decide,checkParts_append,check_first_twenty_seven_parts,
    Bool.true_and,Nat.zero_add]

end Sarkozy.PaperNumbers.HistogramReplay
