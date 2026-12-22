module

public import Supplement.SelectedHistogramLogs
public import Supplement.SelectedHistogramLogsTable

/-! All 5,668 recorded ceilings, aligned with the interval endpoints used
by the paper's physical greedy partition. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

open Sarkozy.PaperNumbers

theorem ceil_binE (j : ℕ) (hj : j < 5668) :
    ⌈(2:ℝ)^40 * Real.log (binE (j+1))⌉₊ = weightAt j := by
  have hi : j+1 < binEnds.length := by rw [binEnds_length]; omega
  have hw : j+1 < logWeights.length := by rw [← table_checked.length_eq]; exact hi
  unfold binE weightAt
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hw]
  exact check_sound (table_checked.get hi hw)

end Sarkozy.RecordInduction.Selected.StagePrice.HistLogs
