module

public import Supplement.SelectedHistogramFirstNineteenParts
public import Supplement.SelectedHistogramPart19
public import Supplement.SelectedHistogramPart20

/-! Both integer weights and the complete greedy replay through physical part twenty. -/
@[expose] public section
namespace Sarkozy.PaperNumbers.HistogramReplay
open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

theorem check_first_twenty_one_parts : checkParts binWeight 0 21 = true :=
  checkParts_succ (checkParts_succ check_first_nineteen_parts Part19.check_part_19) Part20.check_part_20

theorem check_after_twenty_one_parts : checkParts binWeight 21 14 = true ↔ check binWeight = true := by
  rw [←checkParts_all,show 35 = 21+14 by decide,checkParts_append,check_first_twenty_one_parts,
    Bool.true_and,Nat.zero_add]

end Sarkozy.PaperNumbers.HistogramReplay
