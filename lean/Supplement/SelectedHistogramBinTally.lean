module

public import Supplement.SelectedHistogramPartStream

/-! Accumulate the two price sums within each count bin before combining bins.
Most completed blocks of one bin have the same price bucket. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PartStream

/-- Apply the same sparse insertion routine first inside each bin. -/
def groupedEntries (stop : ℕ) (carry : ℕ → PartFold.Carry) (closed : ℕ → List Entry) : List Entry :=
  (List.range stop).flatMap (fun j => PartFold.tally (closed j)) ++ [PartFold.price (carry stop)]

private theorem sum_append (xs ys : List Entry) (d b : ℕ) :
    entrySum (xs ++ ys) d b = entrySum xs d b + entrySum ys d b := by simp [entrySum]

theorem group_sum (stop : ℕ) (carry : ℕ → PartFold.Carry) (closed : ℕ → List Entry) (d b : ℕ) :
    entrySum (groupedEntries stop carry closed) d b = entrySum (blockEntries stop carry closed) d b := by
  have aux (bins : List ℕ) :
      entrySum (bins.flatMap (fun j => PartFold.tally (closed j))) d b = entrySum (bins.flatMap closed) d b := by
    induction bins with
    | nil => rfl
    | cons j js ih => rw [List.flatMap_cons,List.flatMap_cons,sum_append,sum_append,PartFold.tally_sum,ih]
  rw [groupedEntries,blockEntries,sum_append,sum_append,aux]

end Sarkozy.PaperNumbers.HistogramReplay.PartStream
