module

public import Supplement.SelectedHistogramPrimePart34Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart34

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice24_0 : BitSieve.Slice trialDivisors layout 24 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_262144 : BitSieve.Slice trialDivisors layout 24 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_524288 : BitSieve.Slice trialDivisors layout 24 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_786432 : BitSieve.Slice trialDivisors layout 24 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_1048576 : BitSieve.Slice trialDivisors layout 24 1048576 50647 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask24 : layout.CheckedRange 24 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1099223) (by decide +kernel) ((slice24_0.append slice24_262144).append (slice24_524288.append (slice24_786432.append slice24_1048576)))

private theorem slice25_0 : BitSieve.Slice trialDivisors layout 25 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_262144 : BitSieve.Slice trialDivisors layout 25 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_524288 : BitSieve.Slice trialDivisors layout 25 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_786432 : BitSieve.Slice trialDivisors layout 25 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_1048576 : BitSieve.Slice trialDivisors layout 25 1048576 51746 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask25 : layout.CheckedRange 25 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1100322) (by decide +kernel) ((slice25_0.append slice25_262144).append (slice25_524288.append (slice25_786432.append slice25_1048576)))

private theorem slice26_0 : BitSieve.Slice trialDivisors layout 26 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_262144 : BitSieve.Slice trialDivisors layout 26 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_524288 : BitSieve.Slice trialDivisors layout 26 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_786432 : BitSieve.Slice trialDivisors layout 26 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_1048576 : BitSieve.Slice trialDivisors layout 26 1048576 52847 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask26 : layout.CheckedRange 26 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1101423) (by decide +kernel) ((slice26_0.append slice26_262144).append (slice26_524288.append (slice26_786432.append slice26_1048576)))

private theorem slice27_0 : BitSieve.Slice trialDivisors layout 27 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_262144 : BitSieve.Slice trialDivisors layout 27 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_524288 : BitSieve.Slice trialDivisors layout 27 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_786432 : BitSieve.Slice trialDivisors layout 27 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_1048576 : BitSieve.Slice trialDivisors layout 27 1048576 53948 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask27 : layout.CheckedRange 27 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1102524) (by decide +kernel) ((slice27_0.append slice27_262144).append (slice27_524288.append (slice27_786432.append slice27_1048576)))

private theorem slice28_0 : BitSieve.Slice trialDivisors layout 28 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_262144 : BitSieve.Slice trialDivisors layout 28 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_524288 : BitSieve.Slice trialDivisors layout 28 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_786432 : BitSieve.Slice trialDivisors layout 28 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_1048576 : BitSieve.Slice trialDivisors layout 28 1048576 55050 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask28 : layout.CheckedRange 28 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1103626) (by decide +kernel) ((slice28_0.append slice28_262144).append (slice28_524288.append (slice28_786432.append slice28_1048576)))

private theorem slice29_0 : BitSieve.Slice trialDivisors layout 29 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_262144 : BitSieve.Slice trialDivisors layout 29 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_524288 : BitSieve.Slice trialDivisors layout 29 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_786432 : BitSieve.Slice trialDivisors layout 29 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_1048576 : BitSieve.Slice trialDivisors layout 29 1048576 56154 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask29 : layout.CheckedRange 29 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1104730) (by decide +kernel) ((slice29_0.append slice29_262144).append (slice29_524288.append (slice29_786432.append slice29_1048576)))

private theorem slice30_0 : BitSieve.Slice trialDivisors layout 30 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_262144 : BitSieve.Slice trialDivisors layout 30 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_524288 : BitSieve.Slice trialDivisors layout 30 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_786432 : BitSieve.Slice trialDivisors layout 30 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_1048576 : BitSieve.Slice trialDivisors layout 30 1048576 57259 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask30 : layout.CheckedRange 30 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1105835) (by decide +kernel) ((slice30_0.append slice30_262144).append (slice30_524288.append (slice30_786432.append slice30_1048576)))

private theorem slice31_0 : BitSieve.Slice trialDivisors layout 31 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_262144 : BitSieve.Slice trialDivisors layout 31 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_524288 : BitSieve.Slice trialDivisors layout 31 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_786432 : BitSieve.Slice trialDivisors layout 31 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_1048576 : BitSieve.Slice trialDivisors layout 31 1048576 58365 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask31 : layout.CheckedRange 31 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1106941) (by decide +kernel) ((slice31_0.append slice31_262144).append (slice31_524288.append (slice31_786432.append slice31_1048576)))

theorem windowRange24 : layout.CheckedRange 24 8 :=
  (((mask24.append mask25).append (mask26.append mask27)).append ((mask28.append mask29).append (mask30.append mask31)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart34
