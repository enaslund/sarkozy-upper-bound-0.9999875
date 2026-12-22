module

public import Supplement.SelectedHistogramPrimePartOneData
public import Supplement.SelectedHistogramPrimeLayout

/-! Complete primality and count-bin alignment certificates for physical part 1. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePartOne

open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

def layout : PrimeLayout := ⟨1, 260, 88, 4900, rows⟩

def bins : List ℕ := layout.bins

def start (j : ℕ) : ℕ := layout.start j

def labels (j : ℕ) : List ℕ := layout.labels j

private theorem batch0 : layout.CheckedRange 0 8 := by decide +kernel
private theorem batch1 : layout.CheckedRange 8 8 := by decide +kernel
private theorem batch2 : layout.CheckedRange 16 8 := by decide +kernel
private theorem batch3 : layout.CheckedRange 24 8 := by decide +kernel
private theorem batch4 : layout.CheckedRange 32 8 := by decide +kernel
private theorem batch5 : layout.CheckedRange 40 8 := by decide +kernel
private theorem batch6 : layout.CheckedRange 48 8 := by decide +kernel
private theorem batch7 : layout.CheckedRange 56 8 := by decide +kernel
private theorem batch8 : layout.CheckedRange 64 8 := by decide +kernel
private theorem batch9 : layout.CheckedRange 72 8 := by decide +kernel
private theorem batch10 : layout.CheckedRange 80 8 := by decide +kernel

theorem valid : layout.Valid where
  alignment := by
    have h : ∀ j : Fin 88, layout.Aligned j := by decide +kernel
    exact fun j hj => h ⟨j,hj⟩
  indices := by decide +kernel
  initial := by decide +kernel
  final := by decide +kernel
  masks :=
    ((batch0.append batch1).append (batch2.append batch3)).append
      (((batch4.append batch5).append (batch6.append batch7)).append
        (batch8.append (batch9.append batch10)))

theorem labels_eq (j : ℕ) (hj : j < 88) :
    labels j = ((List.range' (start j) (Masks.span (rows j)) 4).filter fun p => p.Prime) :=
  PrimeLayout.labels_eq valid j hj

theorem labels_weight (j p : ℕ) (hj : j < 88) (hp : p ∈ labels j) :
    binWeight p = weightAt (260+j) := PrimeLayout.labels_weight valid j p hj hp

theorem primeList_eq : primeList 1 = bins.flatMap labels := by
  have h := PrimeLayout.primeList_eq valid
  rw [show layout.part = 1 from rfl, ← show bins = layout.bins from rfl,
    ← show labels = layout.labels from rfl] at h
  exact h

end Sarkozy.PaperNumbers.HistogramReplay.PrimePartOne
