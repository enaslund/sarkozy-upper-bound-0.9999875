module

public import Supplement.SelectedHistogramLogsBins
public import Supplement.SelectedHistogramCheck

/-! Executable histogram statement on the actual prime lists, with
integer lookup weights verified against the paper's logarithmic definition. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

open Sarkozy.PaperNumbers

def binWeight (p : ℕ) : ℕ := weightAt (HistogramReplay.upperIndex p)

theorem binU_eq_binWeight (p : ℕ) : binU p = binWeight p := by
  rw [binU, HistogramReplay.binHi_eq_upperIndex]
  exact ceil_binE _ (HistogramReplay.upperIndex_lt p)

theorem histogram_iff : HistogramClaim ↔ HistogramReplay.check binWeight = true :=
  (HistogramReplay.check_iff binWeight binU_eq_binWeight).symm

end Sarkozy.RecordInduction.Selected.StagePrice.HistLogs
