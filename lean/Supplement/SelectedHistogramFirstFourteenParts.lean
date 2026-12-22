module

public import Supplement.SelectedHistogramFirstElevenParts
public import Supplement.SelectedHistogramPart11
public import Supplement.SelectedHistogramPart12
public import Supplement.SelectedHistogramPart13

/-! Both physical histogram weights for the first fourteen greedy parts. -/
@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay
open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

theorem check_first_fourteen_parts : checkParts binWeight 0 14 = true :=
  checkParts_succ (checkParts_succ (checkParts_succ check_first_eleven_parts Part11.check_part_11)
    Part12.check_part_12) Part13.check_part_13

theorem check_after_fourteen_parts : checkParts binWeight 14 21 = true ↔ check binWeight = true := by
  rw [← checkParts_all,show 35 = 14+21 by decide,checkParts_append,check_first_fourteen_parts,
    Bool.true_and,Nat.zero_add]

theorem histogram_iff_after_fourteen_parts : HistogramClaim ↔ checkParts binWeight 14 21 = true :=
  Sarkozy.RecordInduction.Selected.StagePrice.HistLogs.histogram_iff.trans check_after_fourteen_parts.symm

end Sarkozy.PaperNumbers.HistogramReplay
