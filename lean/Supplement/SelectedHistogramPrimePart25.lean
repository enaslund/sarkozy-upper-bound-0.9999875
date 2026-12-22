module

public import Supplement.SelectedHistogramPrimePart25Windows00
public import Supplement.SelectedHistogramPrimePart25Windows01
public import Supplement.SelectedHistogramPrimePart25Windows02
public import Supplement.SelectedHistogramPrimePart25Windows03
public import Supplement.SelectedHistogramPrimePart25Windows04
public import Supplement.SelectedHistogramPrimePart25Windows05
public import Supplement.SelectedHistogramPrimePart25Windows06
public import Supplement.SelectedHistogramPrimePart25Windows07
public import Supplement.SelectedHistogramPrimePart25Windows08
public import Supplement.SelectedHistogramPrimePart25Windows09
public import Supplement.SelectedHistogramPrimePart25Windows10
public import Supplement.SelectedHistogramPrimePart25Windows11
public import Supplement.SelectedHistogramPrimePart25Windows12
public import Supplement.SelectedHistogramPrimePart25Windows13
public import Supplement.SelectedHistogramPrimePart25Windows14
public import Supplement.SelectedHistogramPrimePart25Windows15
public import Supplement.SelectedHistogramPrimePart25Windows16
public import Supplement.SelectedHistogramPrimePart25Windows17
public import Supplement.SelectedHistogramPrimePart25Windows18
public import Supplement.SelectedHistogramPrimePart25Windows19
public import Supplement.SelectedHistogramPrimePart25Windows20
public import Supplement.SelectedHistogramPrimePart25Windows21

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart25

open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

theorem valid : layout.Valid where
  alignment := alignment
  indices := by decide +kernel
  initial := by decide +kernel
  final := by decide +kernel
  masks := ((((windowRange0.append windowRange8).append (windowRange16.append (windowRange24.append windowRange32))).append ((windowRange40.append (windowRange48.append windowRange56)).append (windowRange64.append (windowRange72.append windowRange80)))).append (((windowRange88.append windowRange96).append (windowRange104.append (windowRange112.append windowRange120))).append ((windowRange128.append (windowRange136.append windowRange144)).append (windowRange152.append (windowRange160.append windowRange168)))))

theorem labels_weight (j p : ℕ) (hj : j < 174) (hp : p ∈ labels j) :
    binWeight p = weightAt (3993+j) := PrimeLayout.labels_weight valid j p hj (labels_eq ▸ hp)

theorem primeList_eq : primeList 25 = bins.flatMap labels := by
  have h := PrimeLayout.primeList_eq valid
  rw [show layout.part = 25 from rfl, ← show bins = layout.bins from rfl,
    ← show labels = layout.labels from labels_eq] at h
  exact h

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart25
