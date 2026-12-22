module

public import Supplement.SelectedHistogramPrimePart33Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart33

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice88_0 : BitSieve.Slice trialDivisors layout 88 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_262144 : BitSieve.Slice trialDivisors layout 88 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_524288 : BitSieve.Slice trialDivisors layout 88 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_786432 : BitSieve.Slice trialDivisors layout 88 786432 199329 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask88 : layout.CheckedRange 88 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 985761) (by decide +kernel) ((slice88_0.append slice88_262144).append (slice88_524288.append slice88_786432))

private theorem slice89_0 : BitSieve.Slice trialDivisors layout 89 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_262144 : BitSieve.Slice trialDivisors layout 89 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_524288 : BitSieve.Slice trialDivisors layout 89 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_786432 : BitSieve.Slice trialDivisors layout 89 786432 200314 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask89 : layout.CheckedRange 89 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 986746) (by decide +kernel) ((slice89_0.append slice89_262144).append (slice89_524288.append slice89_786432))

private theorem slice90_0 : BitSieve.Slice trialDivisors layout 90 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_262144 : BitSieve.Slice trialDivisors layout 90 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_524288 : BitSieve.Slice trialDivisors layout 90 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_786432 : BitSieve.Slice trialDivisors layout 90 786432 201301 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask90 : layout.CheckedRange 90 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 987733) (by decide +kernel) ((slice90_0.append slice90_262144).append (slice90_524288.append slice90_786432))

private theorem slice91_0 : BitSieve.Slice trialDivisors layout 91 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_262144 : BitSieve.Slice trialDivisors layout 91 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_524288 : BitSieve.Slice trialDivisors layout 91 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_786432 : BitSieve.Slice trialDivisors layout 91 786432 202288 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask91 : layout.CheckedRange 91 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 988720) (by decide +kernel) ((slice91_0.append slice91_262144).append (slice91_524288.append slice91_786432))

private theorem slice92_0 : BitSieve.Slice trialDivisors layout 92 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_262144 : BitSieve.Slice trialDivisors layout 92 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_524288 : BitSieve.Slice trialDivisors layout 92 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_786432 : BitSieve.Slice trialDivisors layout 92 786432 203278 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask92 : layout.CheckedRange 92 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 989710) (by decide +kernel) ((slice92_0.append slice92_262144).append (slice92_524288.append slice92_786432))

private theorem slice93_0 : BitSieve.Slice trialDivisors layout 93 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_262144 : BitSieve.Slice trialDivisors layout 93 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_524288 : BitSieve.Slice trialDivisors layout 93 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_786432 : BitSieve.Slice trialDivisors layout 93 786432 204267 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask93 : layout.CheckedRange 93 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 990699) (by decide +kernel) ((slice93_0.append slice93_262144).append (slice93_524288.append slice93_786432))

private theorem slice94_0 : BitSieve.Slice trialDivisors layout 94 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_262144 : BitSieve.Slice trialDivisors layout 94 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_524288 : BitSieve.Slice trialDivisors layout 94 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_786432 : BitSieve.Slice trialDivisors layout 94 786432 205257 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask94 : layout.CheckedRange 94 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 991689) (by decide +kernel) ((slice94_0.append slice94_262144).append (slice94_524288.append slice94_786432))

private theorem slice95_0 : BitSieve.Slice trialDivisors layout 95 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_262144 : BitSieve.Slice trialDivisors layout 95 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_524288 : BitSieve.Slice trialDivisors layout 95 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_786432 : BitSieve.Slice trialDivisors layout 95 786432 206250 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask95 : layout.CheckedRange 95 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 992682) (by decide +kernel) ((slice95_0.append slice95_262144).append (slice95_524288.append slice95_786432))

theorem windowRange88 : layout.CheckedRange 88 8 :=
  (((mask88.append mask89).append (mask90.append mask91)).append ((mask92.append mask93).append (mask94.append mask95)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart33
