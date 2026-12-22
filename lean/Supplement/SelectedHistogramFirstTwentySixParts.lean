module

public import Supplement.SelectedHistogramFirstTwentyFiveParts
public import Supplement.SelectedHistogramPart25

/-! Both integer weights and all greedy steps through physical part 25. -/
@[expose] public section
namespace Sarkozy.PaperNumbers.HistogramReplay
open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

theorem check_first_twenty_six_parts : checkParts binWeight 0 26 = true :=
  checkParts_succ check_first_twenty_five_parts Part25.check_part_25

theorem check_after_twenty_six_parts : checkParts binWeight 26 9 = true ↔ check binWeight = true := by
  rw [←checkParts_all,show 35 = 26+9 by decide,checkParts_append,check_first_twenty_six_parts,
    Bool.true_and,Nat.zero_add]

end Sarkozy.PaperNumbers.HistogramReplay
