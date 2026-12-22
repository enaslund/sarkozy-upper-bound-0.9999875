module

public import Supplement.SelectedHistogramPrimePart34Windows00
public import Supplement.SelectedHistogramPrimePart34Windows01
public import Supplement.SelectedHistogramPrimePart34Windows02
public import Supplement.SelectedHistogramPrimePart34Windows03
public import Supplement.SelectedHistogramPrimePart34Windows04
public import Supplement.SelectedHistogramPrimePart34Windows05
public import Supplement.SelectedHistogramPrimePart34Windows06
public import Supplement.SelectedHistogramPrimePart34Windows07
public import Supplement.SelectedHistogramPrimePart34Windows08
public import Supplement.SelectedHistogramPrimePart34Windows09
public import Supplement.SelectedHistogramPrimePart34Windows10
public import Supplement.SelectedHistogramPrimePart34Windows11
public import Supplement.SelectedHistogramPrimePart34Windows12
public import Supplement.SelectedHistogramPrimePart34Windows13

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart34

open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

theorem valid : layout.Valid where
  alignment := alignment
  indices := by decide +kernel
  initial := by decide +kernel
  final := by decide +kernel
  masks := (((windowRange0.append (windowRange8.append windowRange16)).append ((windowRange24.append windowRange32).append (windowRange40.append windowRange48))).append ((windowRange56.append (windowRange64.append windowRange72)).append ((windowRange80.append windowRange88).append (windowRange96.append windowRange104))))

theorem labels_weight (j p : ℕ) (hj : j < 112) (hp : p ∈ labels j) :
    binWeight p = weightAt (5556+j) := PrimeLayout.labels_weight valid j p hj (labels_eq ▸ hp)

theorem primeList_eq : primeList 34 = bins.flatMap labels := by
  have h := PrimeLayout.primeList_eq valid
  rw [show layout.part = 34 from rfl, ← show bins = layout.bins from rfl,
    ← show labels = layout.labels from labels_eq] at h
  exact h

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart34
