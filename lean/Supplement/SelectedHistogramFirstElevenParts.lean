module

public import Supplement.SelectedHistogramFirstTenParts
public import Supplement.SelectedHistogramPart10

/-! Kernel replay of both histogram weights on physical parts 0 through 10. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay

open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

theorem check_first_eleven_parts : checkParts binWeight 0 11 = true :=
  checkParts_succ check_first_ten_parts Part10.check_part_10

theorem check_after_eleven_parts : checkParts binWeight 11 24 = true ↔ check binWeight = true := by
  rw [← checkParts_all,show 35 = 11+24 by decide,checkParts_append,check_first_eleven_parts,
    Bool.true_and,Nat.zero_add]

theorem histogram_iff_after_eleven_parts : HistogramClaim ↔ checkParts binWeight 11 24 = true :=
  Sarkozy.RecordInduction.Selected.StagePrice.HistLogs.histogram_iff.trans check_after_eleven_parts.symm

end Sarkozy.PaperNumbers.HistogramReplay
