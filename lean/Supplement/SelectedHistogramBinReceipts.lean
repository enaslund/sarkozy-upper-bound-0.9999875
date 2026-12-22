module

public import Supplement.SelectedHistogramBinTally

/-! Bound memory in the large physical parts by checking each bin's count and
two price sums separately. The final block is added once, after the last bin. -/

@[expose] public section
namespace Sarkozy.PaperNumbers.HistogramReplay.PartStream

def summaryEntries (stop : ℕ) (carry : ℕ → PartFold.Carry) (sums : ℕ → List Entry) : List Entry :=
  (List.range stop).flatMap sums ++ [PartFold.price (carry stop)]

theorem grouped_eq_summary {stop : ℕ} (carry : ℕ → PartFold.Carry)
    (closed sums : ℕ → List Entry)
    (h : ∀ j < stop, PartFold.tally (closed j) = sums j) :
    groupedEntries stop carry closed = summaryEntries stop carry sums := by
  unfold groupedEntries summaryEntries
  congr 1
  apply List.flatMap_congr
  exact fun j hj => h j (List.mem_range.mp hj)

theorem length_of_receipts {stop : ℕ} (carry : ℕ → PartFold.Carry)
    (closed : ℕ → List Entry) (n : ℕ → ℕ) (h : ∀ j < stop, (closed j).length = n j) :
    (blockEntries stop carry closed).length = ((List.range stop).map n).sum + 1 := by
  simp only [blockEntries,List.length_append,List.length_cons,List.length_nil,List.length_flatMap]
  congr 2
  apply List.map_congr_left
  exact fun j hj => h j (List.mem_range.mp hj)

end Sarkozy.PaperNumbers.HistogramReplay.PartStream
