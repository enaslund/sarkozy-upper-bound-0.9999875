module

public import Supplement.SelectedHistogramPrimePart32Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart32

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice24_0 : BitSieve.Slice trialDivisors layout 24 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_262144 : BitSieve.Slice trialDivisors layout 24 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_524288 : BitSieve.Slice trialDivisors layout 24 524288 252784 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask24 : layout.CheckedRange 24 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 777072) (by decide +kernel) (slice24_0.append (slice24_262144.append slice24_524288))

private theorem slice25_0 : BitSieve.Slice trialDivisors layout 25 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_262144 : BitSieve.Slice trialDivisors layout 25 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_524288 : BitSieve.Slice trialDivisors layout 25 524288 253560 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask25 : layout.CheckedRange 25 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 777848) (by decide +kernel) (slice25_0.append (slice25_262144.append slice25_524288))

private theorem slice26_0 : BitSieve.Slice trialDivisors layout 26 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_262144 : BitSieve.Slice trialDivisors layout 26 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_524288 : BitSieve.Slice trialDivisors layout 26 524288 254339 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask26 : layout.CheckedRange 26 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 778627) (by decide +kernel) (slice26_0.append (slice26_262144.append slice26_524288))

private theorem slice27_0 : BitSieve.Slice trialDivisors layout 27 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_262144 : BitSieve.Slice trialDivisors layout 27 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_524288 : BitSieve.Slice trialDivisors layout 27 524288 255117 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask27 : layout.CheckedRange 27 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 779405) (by decide +kernel) (slice27_0.append (slice27_262144.append slice27_524288))

private theorem slice28_0 : BitSieve.Slice trialDivisors layout 28 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_262144 : BitSieve.Slice trialDivisors layout 28 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_524288 : BitSieve.Slice trialDivisors layout 28 524288 255896 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask28 : layout.CheckedRange 28 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 780184) (by decide +kernel) (slice28_0.append (slice28_262144.append slice28_524288))

private theorem slice29_0 : BitSieve.Slice trialDivisors layout 29 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_262144 : BitSieve.Slice trialDivisors layout 29 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_524288 : BitSieve.Slice trialDivisors layout 29 524288 256677 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask29 : layout.CheckedRange 29 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 780965) (by decide +kernel) (slice29_0.append (slice29_262144.append slice29_524288))

private theorem slice30_0 : BitSieve.Slice trialDivisors layout 30 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_262144 : BitSieve.Slice trialDivisors layout 30 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_524288 : BitSieve.Slice trialDivisors layout 30 524288 257457 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask30 : layout.CheckedRange 30 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 781745) (by decide +kernel) (slice30_0.append (slice30_262144.append slice30_524288))

private theorem slice31_0 : BitSieve.Slice trialDivisors layout 31 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_262144 : BitSieve.Slice trialDivisors layout 31 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_524288 : BitSieve.Slice trialDivisors layout 31 524288 258239 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask31 : layout.CheckedRange 31 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 782527) (by decide +kernel) (slice31_0.append (slice31_262144.append slice31_524288))

theorem windowRange24 : layout.CheckedRange 24 8 :=
  (((mask24.append mask25).append (mask26.append mask27)).append ((mask28.append mask29).append (mask30.append mask31)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart32
