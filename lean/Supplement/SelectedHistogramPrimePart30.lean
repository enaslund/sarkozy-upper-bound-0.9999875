module

public import Supplement.SelectedHistogramPrimePart30Windows00
public import Supplement.SelectedHistogramPrimePart30Windows01
public import Supplement.SelectedHistogramPrimePart30Windows02
public import Supplement.SelectedHistogramPrimePart30Windows03
public import Supplement.SelectedHistogramPrimePart30Windows04
public import Supplement.SelectedHistogramPrimePart30Windows05
public import Supplement.SelectedHistogramPrimePart30Windows06
public import Supplement.SelectedHistogramPrimePart30Windows07
public import Supplement.SelectedHistogramPrimePart30Windows08
public import Supplement.SelectedHistogramPrimePart30Windows09
public import Supplement.SelectedHistogramPrimePart30Windows10
public import Supplement.SelectedHistogramPrimePart30Windows11
public import Supplement.SelectedHistogramPrimePart30Windows12
public import Supplement.SelectedHistogramPrimePart30Windows13
public import Supplement.SelectedHistogramPrimePart30Windows14
public import Supplement.SelectedHistogramPrimePart30Windows15
public import Supplement.SelectedHistogramPrimePart30Windows16
public import Supplement.SelectedHistogramPrimePart30Windows17
public import Supplement.SelectedHistogramPrimePart30Windows18
public import Supplement.SelectedHistogramPrimePart30Windows19
public import Supplement.SelectedHistogramPrimePart30Windows20
public import Supplement.SelectedHistogramPrimePart30Windows21

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart30

open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

theorem valid : layout.Valid where
  alignment := alignment
  indices := by decide +kernel
  initial := by decide +kernel
  final := by decide +kernel
  masks := ((((windowRange0.append windowRange8).append (windowRange16.append (windowRange24.append windowRange32))).append ((windowRange40.append (windowRange48.append windowRange56)).append (windowRange64.append (windowRange72.append windowRange80)))).append (((windowRange88.append windowRange96).append (windowRange104.append (windowRange112.append windowRange120))).append ((windowRange128.append (windowRange136.append windowRange144)).append (windowRange152.append (windowRange160.append windowRange168)))))

theorem labels_weight (j p : ℕ) (hj : j < 174) (hp : p ∈ labels j) :
    binWeight p = weightAt (4862+j) := PrimeLayout.labels_weight valid j p hj (labels_eq ▸ hp)

theorem primeList_eq : primeList 30 = bins.flatMap labels := by
  have h := PrimeLayout.primeList_eq valid
  rw [show layout.part = 30 from rfl, ← show bins = layout.bins from rfl,
    ← show labels = layout.labels from labels_eq] at h
  exact h

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart30
