module

public import Supplement.SelectedHistogramMasks

/-! Coverage and weight correctness for any physical prime part, using one
list of checked primality masks per count bin. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay

open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

structure PrimeLayout where
  part : ℕ
  firstBin : ℕ
  numBins : ℕ
  cutoff : ℕ
  rows : ℕ → List Masks.Row

namespace PrimeLayout

def bins (L : PrimeLayout) : List ℕ := List.range L.numBins

def start (L : PrimeLayout) (j : ℕ) : ℕ :=
  4 * (max (partE L.part) (min (partE (L.part+1)) (binE (L.firstBin+j))) / 4) + 3

def labels (L : PrimeLayout) (j : ℕ) : List ℕ := Masks.decode (L.start j) (L.rows j)

def Aligned (L : PrimeLayout) (j : ℕ) : Prop :=
  L.start j + 4 * Masks.span (L.rows j) = L.start (j+1) ∧
  2^24 ≤ L.start j ∧ L.cutoff < L.start j ∧ L.start (j+1) ≤ XCh + 3 ∧
  (L.start (j+1)).sqrt ≤ L.cutoff ∧
  binE (L.firstBin+j) ≤ L.start j ∧ L.start (j+1) ≤ binE (L.firstBin+j+1) + 3

instance (L : PrimeLayout) (j : ℕ) : Decidable (L.Aligned j) := by
  unfold Aligned
  infer_instance

def checked (L : PrimeLayout) (j : ℕ) : Bool :=
  Masks.check (L.start j) (Nat.factorialBinarySplitting L.cutoff) (L.rows j)

/-- Separate bounded groups permit the kernel to release the reduction state
from one batch of gcd comparisons before it starts the next. -/
def CheckedRange (L : PrimeLayout) (start count : ℕ) : Prop :=
  ∀ i : Fin count, L.checked (start+i) = true

instance (L : PrimeLayout) (start count : ℕ) : Decidable (L.CheckedRange start count) := by
  unfold CheckedRange
  infer_instance

theorem CheckedRange.append {L : PrimeLayout} {lo a b : ℕ} (hl : L.CheckedRange lo a)
    (hr : L.CheckedRange (lo+a) b) : L.CheckedRange lo (a+b) := by
  intro i
  by_cases hi : i.val < a
  · exact hl ⟨i,hi⟩
  · have h := hr ⟨i.val-a,by have := i.isLt; omega⟩
    change L.checked (lo+a+(i.val-a)) = true at h
    simpa only [show lo+a+(i.val-a) = lo+i.val by omega] using h

/-- Grid alignment and finite verification obligations for an entire part. -/
structure Valid (L : PrimeLayout) : Prop where
  alignment : ∀ j < L.numBins, L.Aligned j
  indices : L.firstBin + L.numBins ≤ 5668
  initial : L.start 0 = 4 * (partE L.part / 4) + 3
  final : L.start L.numBins = 4 * (partE (L.part+1) / 4) + 3
  masks : L.CheckedRange 0 L.numBins

theorem labels_eq {L : PrimeLayout} (h : L.Valid) (j : ℕ) (hj : j < L.numBins) :
    L.labels j = ((List.range' (L.start j) (Masks.span (L.rows j)) 4).filter fun p => p.Prime) := by
  obtain ⟨hend,hl,hm,_,hs,_,_⟩ := h.alignment j hj
  apply Masks.decode_primes _ L.cutoff _ (by omega) hm (hend ▸ hs)
  simpa only [Nat.zero_add,checked] using h.masks ⟨j,hj⟩

theorem labels_weight {L : PrimeLayout} (h : L.Valid) (j p : ℕ) (hj : j < L.numBins)
    (hp : p ∈ L.labels j) : binWeight p = weightAt (L.firstBin+j) := by
  rw [labels_eq h j hj] at hp
  obtain ⟨⟨i,hi,rfl⟩,_⟩ := (List.mem_filter.mp hp).imp_left List.mem_range'.mp
  obtain ⟨hend,hs,_,hx,_,hl,hh⟩ := h.alignment j hj
  have := h.indices
  unfold binWeight
  rw [upperIndex_of_interval (i := L.firstBin+j) (by omega) (by omega) (by omega) (by omega)]

private def count (L : PrimeLayout) : ℕ → ℕ
  | 0 => 0
  | j+1 => count L j + Masks.span (L.rows j)

private theorem start_count {L : PrimeLayout} (h : L.Valid) (n : ℕ) (hn : n ≤ L.numBins) :
    L.start 0 + 4*count L n = L.start n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have he := (h.alignment n (by omega)).1
    rw [count,Nat.mul_add,← Nat.add_assoc,ih (by omega),he]

private theorem prefix_eq {L : PrimeLayout} (h : L.Valid) (n : ℕ) (hn : n ≤ L.numBins) :
    (List.range n).flatMap L.labels =
      ((List.range' (L.start 0) (count L n) 4).filter fun p => p.Prime) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih (by omega),
      labels_eq h _ (by omega),← start_count h n (by omega),← List.filter_append,List.range'_append]
    rfl

theorem primeList_eq {L : PrimeLayout} (h : L.Valid) :
    primeList L.part = L.bins.flatMap L.labels := by
  have hc := start_count h L.numBins le_rfl
  rw [h.initial,h.final] at hc
  have hn : count L L.numBins = partE (L.part+1)/4 - partE L.part/4 := by omega
  rw [bins,prefix_eq h _ le_rfl,h.initial,hn]
  rfl

end PrimeLayout
end Sarkozy.PaperNumbers.HistogramReplay
