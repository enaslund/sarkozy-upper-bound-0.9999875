module

public import Supplement.SelectedHistogramPartFold

/-! Compact block-head receipts and bounded greedy replay for complete parts. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PartStream

open PartFold

/-- The first block may cross the bin boundary. All subsequent completed
blocks have the regular bucket. Successive heads are encoded by their
distance in the residue-three progression. -/
def headRow (first regular head : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => [(first,head)]
  | gap :: gaps => (first,head) :: headRow regular regular (head+4*gap) gaps

def prices (heads : List (ℕ × ℕ)) : List Entry :=
  heads.map fun e => (e.1,weight 2 e.2,weight 3 e.2)

def blockEntries (stop : ℕ) (carry : ℕ → Carry) (closed : ℕ → List Entry) : List Entry :=
  (List.range stop).flatMap closed ++ [price (carry stop)]

def transition (labels : ℕ → List ℕ) (w : ℕ → ℕ) (carry : ℕ → Carry)
    (closed : ℕ → List Entry) (j : ℕ) : Prop :=
  (labels j).foldl (step (w j)) ⟨carry j,[]⟩ = ⟨carry (j+1),(closed j).reverse⟩

instance (labels : ℕ → List ℕ) (w : ℕ → ℕ) (carry : ℕ → Carry)
    (closed : ℕ → List Entry) (j : ℕ) : Decidable (transition labels w carry closed j) := by
  unfold transition
  infer_instance

def CheckedRange (P : ℕ → Prop) (lo count : ℕ) : Prop := ∀ i : Fin count, P (lo+i)

instance (P : ℕ → Prop) [DecidablePred P] (lo count : ℕ) : Decidable (CheckedRange P lo count) := by
  unfold CheckedRange
  infer_instance

theorem CheckedRange.append {P : ℕ → Prop} {lo a b : ℕ} (hl : CheckedRange P lo a)
    (hr : CheckedRange P (lo+a) b) : CheckedRange P lo (a+b) := by
  intro i
  by_cases hi : i.val < a
  · exact hl ⟨i,hi⟩
  · have ht := hr ⟨i.val-a,by have := i.isLt; omega⟩
    change P (lo+a+(i.val-a)) at ht
    simpa only [show lo+a+(i.val-a) = lo+i.val by omega] using ht

/-- The carried head and weight, together with the kernel-checked closed
entries of each bin, recover the original greedy list of block prices. -/
theorem entries_of_checked (u w : ℕ → ℕ) (k stop : ℕ) (labels : ℕ → List ℕ)
    (carry : ℕ → Carry) (closed : ℕ → List Entry)
    (hprimes : primeList k = (List.range stop).flatMap labels)
    (hw : ∀ j < stop, ∀ p ∈ labels j, u p = w j)
    (hc : CheckedRange (transition labels w carry closed) 0 stop)
    (h0 : carry 0 = empty) : entries u k = blockEntries stop carry closed := by
  have ht (j : ℕ) (hj : j < stop) : transition labels w carry closed j := by
    simpa only [Nat.zero_add] using hc ⟨j,hj⟩
  have h := fold_bins u labels w carry closed stop hw ht 0 stop (by omega) []
  rw [h0] at h
  rw [PartFold.entries_eq,hprimes,List.range_eq_range',h]
  simp [finish,blockEntries,List.range_eq_range']

end Sarkozy.PaperNumbers.HistogramReplay.PartStream
