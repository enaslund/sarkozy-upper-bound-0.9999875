module

public import Supplement.SelectedHistogramPrimePartZeroData
public import Supplement.SelectedHistogramPrimeLayout

/-! Complete primality and count-bin alignment certificates for physical part 0. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePartZero

open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

def layout : PrimeLayout := ⟨0, 174, 87, 4800, rows⟩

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
private theorem batch10 : layout.CheckedRange 80 7 := by decide +kernel

theorem valid : layout.Valid where
  alignment := by
    have h : ∀ j : Fin 87, layout.Aligned j := by decide +kernel
    exact fun j hj => h ⟨j,hj⟩
  indices := by decide +kernel
  initial := by decide +kernel
  final := by decide +kernel
  masks :=
    ((batch0.append batch1).append (batch2.append batch3)).append
      (((batch4.append batch5).append (batch6.append batch7)).append
        (batch8.append (batch9.append batch10)))

theorem labels_eq (j : ℕ) (hj : j < 87) :
    labels j = ((List.range' (start j) (Masks.span (rows j)) 4).filter fun p => p.Prime) :=
  PrimeLayout.labels_eq valid j hj

theorem labels_weight (j p : ℕ) (hj : j < 87) (hp : p ∈ labels j) :
    binWeight p = weightAt (174+j) := PrimeLayout.labels_weight valid j p hj hp

theorem primeList_eq : primeList 0 = bins.flatMap labels := by
  have h := PrimeLayout.primeList_eq valid
  rw [show layout.part = 0 from rfl, ← show bins = layout.bins from rfl,
    ← show labels = layout.labels from rfl] at h
  exact h

end Sarkozy.PaperNumbers.HistogramReplay.PrimePartZero
