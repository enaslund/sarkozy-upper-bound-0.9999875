module

public import Supplement.SelectedHistogramFirstFourteenParts
public import Supplement.SelectedHistogramPart14
public import Supplement.SelectedHistogramPart15
public import Supplement.SelectedHistogramPart16
public import Supplement.SelectedHistogramPart17
public import Supplement.SelectedHistogramPart18

/-! The first nineteen physical histogram parts, including all block boundaries. -/
@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay
open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

theorem check_first_nineteen_parts : checkParts binWeight 0 19 = true :=
  checkParts_succ (checkParts_succ (checkParts_succ (checkParts_succ (checkParts_succ
    check_first_fourteen_parts Part14.check_part_14) Part15.check_part_15)
    Part16.check_part_16) Part17.check_part_17) Part18.check_part_18

theorem check_after_nineteen_parts : checkParts binWeight 19 16 = true ↔ check binWeight = true := by
  rw [← checkParts_all,show 35 = 19+16 by decide,checkParts_append,check_first_nineteen_parts,
    Bool.true_and,Nat.zero_add]

end Sarkozy.PaperNumbers.HistogramReplay
