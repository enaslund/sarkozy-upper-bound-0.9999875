module

public import Supplement.SelectedHistogramPrimePart3Data
public import Supplement.SelectedHistogramPrimeLayout

/-! Mask and interval proofs for every count bin intersecting physical part 3. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart3

open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

def layout : PrimeLayout := ⟨3, 416, 19, 5086, rows⟩

def bins : List ℕ := layout.bins

def labels (j : ℕ) : List ℕ := layout.labels j

private theorem batch0 : layout.CheckedRange 0 8 := by decide +kernel
private theorem batch1 : layout.CheckedRange 8 8 := by decide +kernel
private theorem batch2 : layout.CheckedRange 16 3 := by decide +kernel

theorem valid : layout.Valid where
  alignment := by
    have h : ∀ j : Fin 19, layout.Aligned j := by decide +kernel
    exact fun j hj => h ⟨j,hj⟩
  indices := by decide +kernel
  initial := by decide +kernel
  final := by decide +kernel
  masks := (batch0.append (batch1.append batch2))

theorem labels_weight (j p : ℕ) (hj : j < 19) (hp : p ∈ labels j) :
    binWeight p = weightAt (416+j) := PrimeLayout.labels_weight valid j p hj hp

theorem primeList_eq : primeList 3 = bins.flatMap labels := by
  have h := PrimeLayout.primeList_eq valid
  rw [show layout.part = 3 from rfl, ← show bins = layout.bins from rfl,
    ← show labels = layout.labels from rfl] at h
  exact h

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart3
