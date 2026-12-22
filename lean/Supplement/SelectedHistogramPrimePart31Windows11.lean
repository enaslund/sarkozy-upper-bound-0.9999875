module

public import Supplement.SelectedHistogramPrimePart31Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart31

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice88_0 : BitSieve.Slice trialDivisors layout 88 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_262144 : BitSieve.Slice trialDivisors layout 88 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_524288 : BitSieve.Slice trialDivisors layout 88 524288 172573 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask88 : layout.CheckedRange 88 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 696861) (by decide +kernel) (slice88_0.append (slice88_262144.append slice88_524288))

private theorem slice89_0 : BitSieve.Slice trialDivisors layout 89 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_262144 : BitSieve.Slice trialDivisors layout 89 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_524288 : BitSieve.Slice trialDivisors layout 89 524288 173271 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask89 : layout.CheckedRange 89 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 697559) (by decide +kernel) (slice89_0.append (slice89_262144.append slice89_524288))

private theorem slice90_0 : BitSieve.Slice trialDivisors layout 90 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_262144 : BitSieve.Slice trialDivisors layout 90 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_524288 : BitSieve.Slice trialDivisors layout 90 524288 173968 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask90 : layout.CheckedRange 90 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 698256) (by decide +kernel) (slice90_0.append (slice90_262144.append slice90_524288))

private theorem slice91_0 : BitSieve.Slice trialDivisors layout 91 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_262144 : BitSieve.Slice trialDivisors layout 91 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_524288 : BitSieve.Slice trialDivisors layout 91 524288 174666 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask91 : layout.CheckedRange 91 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 698954) (by decide +kernel) (slice91_0.append (slice91_262144.append slice91_524288))

private theorem slice92_0 : BitSieve.Slice trialDivisors layout 92 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_262144 : BitSieve.Slice trialDivisors layout 92 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_524288 : BitSieve.Slice trialDivisors layout 92 524288 175365 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask92 : layout.CheckedRange 92 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 699653) (by decide +kernel) (slice92_0.append (slice92_262144.append slice92_524288))

private theorem slice93_0 : BitSieve.Slice trialDivisors layout 93 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_262144 : BitSieve.Slice trialDivisors layout 93 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_524288 : BitSieve.Slice trialDivisors layout 93 524288 176064 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask93 : layout.CheckedRange 93 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 700352) (by decide +kernel) (slice93_0.append (slice93_262144.append slice93_524288))

private theorem slice94_0 : BitSieve.Slice trialDivisors layout 94 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_262144 : BitSieve.Slice trialDivisors layout 94 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_524288 : BitSieve.Slice trialDivisors layout 94 524288 176765 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask94 : layout.CheckedRange 94 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 701053) (by decide +kernel) (slice94_0.append (slice94_262144.append slice94_524288))

private theorem slice95_0 : BitSieve.Slice trialDivisors layout 95 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_262144 : BitSieve.Slice trialDivisors layout 95 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_524288 : BitSieve.Slice trialDivisors layout 95 524288 177466 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask95 : layout.CheckedRange 95 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 701754) (by decide +kernel) (slice95_0.append (slice95_262144.append slice95_524288))

theorem windowRange88 : layout.CheckedRange 88 8 :=
  (((mask88.append mask89).append (mask90.append mask91)).append ((mask92.append mask93).append (mask94.append mask95)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart31
