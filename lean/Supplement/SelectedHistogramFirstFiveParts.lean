module

public import Supplement.SelectedHistogramFirstTwoParts
public import Supplement.SelectedHistogramPart2
public import Supplement.SelectedHistogramPart3
public import Supplement.SelectedHistogramPart4

/-! The kernel has checked both histogram weights on physical parts 0 through 4.
The remaining comparison starts at part 5 and ends at part 34. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay

open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

theorem checkParts_succ {u : ℕ → ℕ} {k : ℕ} (hpre : checkParts u 0 k = true)
    (nextPart : checkParts u k 1 = true) : checkParts u 0 (k+1) = true := by
  rw [checkParts_append,Nat.zero_add,hpre,nextPart,Bool.true_and]

theorem check_first_five_parts : checkParts binWeight 0 5 = true :=
  checkParts_succ (checkParts_succ (checkParts_succ check_first_two_parts Part2.check_part_2)
    Part3.check_part_3) Part4.check_part_4

theorem check_after_five_parts : checkParts binWeight 5 30 = true ↔ check binWeight = true := by
  rw [← checkParts_all,show 35 = 5+30 by decide,checkParts_append,check_first_five_parts,
    Bool.true_and,Nat.zero_add]

theorem histogram_iff_after_five_parts : HistogramClaim ↔ checkParts binWeight 5 30 = true :=
  Sarkozy.RecordInduction.Selected.StagePrice.HistLogs.histogram_iff.trans check_after_five_parts.symm

end Sarkozy.PaperNumbers.HistogramReplay
