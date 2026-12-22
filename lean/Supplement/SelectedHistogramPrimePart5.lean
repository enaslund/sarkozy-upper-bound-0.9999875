module

public import Supplement.SelectedHistogramPrimePart5Data
public import Supplement.SelectedHistogramPrimeLayout

/-! Mask and interval proofs for every count bin intersecting physical part 5. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart5

open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

def layout : PrimeLayout := ⟨5, 520, 175, 5792, rows⟩

def bins : List ℕ := layout.bins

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
private theorem batch11 : layout.CheckedRange 88 8 := by decide +kernel
private theorem batch12 : layout.CheckedRange 96 8 := by decide +kernel
private theorem batch13 : layout.CheckedRange 104 8 := by decide +kernel
private theorem batch14 : layout.CheckedRange 112 8 := by decide +kernel
private theorem batch15 : layout.CheckedRange 120 8 := by decide +kernel
private theorem batch16 : layout.CheckedRange 128 8 := by decide +kernel
private theorem batch17 : layout.CheckedRange 136 8 := by decide +kernel
private theorem batch18 : layout.CheckedRange 144 8 := by decide +kernel
private theorem batch19 : layout.CheckedRange 152 8 := by decide +kernel
private theorem batch20 : layout.CheckedRange 160 8 := by decide +kernel
private theorem batch21 : layout.CheckedRange 168 7 := by decide +kernel

theorem valid : layout.Valid where
  alignment := by
    have h : ∀ j : Fin 175, layout.Aligned j := by decide +kernel
    exact fun j hj => h ⟨j,hj⟩
  indices := by decide +kernel
  initial := by decide +kernel
  final := by decide +kernel
  masks := ((((batch0.append batch1).append (batch2.append (batch3.append batch4))).append ((batch5.append (batch6.append batch7)).append (batch8.append (batch9.append batch10)))).append (((batch11.append batch12).append (batch13.append (batch14.append batch15))).append ((batch16.append (batch17.append batch18)).append (batch19.append (batch20.append batch21)))))

theorem labels_weight (j p : ℕ) (hj : j < 175) (hp : p ∈ labels j) :
    binWeight p = weightAt (520+j) := PrimeLayout.labels_weight valid j p hj hp

theorem primeList_eq : primeList 5 = bins.flatMap labels := by
  have h := PrimeLayout.primeList_eq valid
  rw [show layout.part = 5 from rfl, ← show bins = layout.bins from rfl,
    ← show labels = layout.labels from rfl] at h
  exact h

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart5
