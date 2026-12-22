module

public import Supplement.SelectedHistogramPrimePart32Windows00
public import Supplement.SelectedHistogramPrimePart32Windows01
public import Supplement.SelectedHistogramPrimePart32Windows02
public import Supplement.SelectedHistogramPrimePart32Windows03
public import Supplement.SelectedHistogramPrimePart32Windows04
public import Supplement.SelectedHistogramPrimePart32Windows05
public import Supplement.SelectedHistogramPrimePart32Windows06
public import Supplement.SelectedHistogramPrimePart32Windows07
public import Supplement.SelectedHistogramPrimePart32Windows08
public import Supplement.SelectedHistogramPrimePart32Windows09
public import Supplement.SelectedHistogramPrimePart32Windows10
public import Supplement.SelectedHistogramPrimePart32Windows11
public import Supplement.SelectedHistogramPrimePart32Windows12
public import Supplement.SelectedHistogramPrimePart32Windows13
public import Supplement.SelectedHistogramPrimePart32Windows14
public import Supplement.SelectedHistogramPrimePart32Windows15
public import Supplement.SelectedHistogramPrimePart32Windows16
public import Supplement.SelectedHistogramPrimePart32Windows17
public import Supplement.SelectedHistogramPrimePart32Windows18
public import Supplement.SelectedHistogramPrimePart32Windows19
public import Supplement.SelectedHistogramPrimePart32Windows20
public import Supplement.SelectedHistogramPrimePart32Windows21

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart32

open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

theorem valid : layout.Valid where
  alignment := alignment
  indices := by decide +kernel
  initial := by decide +kernel
  final := by decide +kernel
  masks := ((((windowRange0.append windowRange8).append (windowRange16.append (windowRange24.append windowRange32))).append ((windowRange40.append (windowRange48.append windowRange56)).append (windowRange64.append (windowRange72.append windowRange80)))).append (((windowRange88.append windowRange96).append (windowRange104.append (windowRange112.append windowRange120))).append ((windowRange128.append (windowRange136.append windowRange144)).append (windowRange152.append (windowRange160.append windowRange168)))))

theorem labels_weight (j p : ℕ) (hj : j < 175) (hp : p ∈ labels j) :
    binWeight p = weightAt (5208+j) := PrimeLayout.labels_weight valid j p hj (labels_eq ▸ hp)

theorem primeList_eq : primeList 32 = bins.flatMap labels := by
  have h := PrimeLayout.primeList_eq valid
  rw [show layout.part = 32 from rfl, ← show bins = layout.bins from rfl,
    ← show labels = layout.labels from labels_eq] at h
  exact h

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart32
