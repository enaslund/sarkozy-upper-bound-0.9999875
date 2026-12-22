module

public import Supplement.SelectedHistogramPrimePart33Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart33

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice120_0 : BitSieve.Slice trialDivisors layout 120 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_262144 : BitSieve.Slice trialDivisors layout 120 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_524288 : BitSieve.Slice trialDivisors layout 120 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_786432 : BitSieve.Slice trialDivisors layout 120 786432 231367 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask120 : layout.CheckedRange 120 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1017799) (by decide +kernel) ((slice120_0.append slice120_262144).append (slice120_524288.append slice120_786432))

private theorem slice121_0 : BitSieve.Slice trialDivisors layout 121 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_262144 : BitSieve.Slice trialDivisors layout 121 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_524288 : BitSieve.Slice trialDivisors layout 121 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_786432 : BitSieve.Slice trialDivisors layout 121 786432 232384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask121 : layout.CheckedRange 121 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1018816) (by decide +kernel) ((slice121_0.append slice121_262144).append (slice121_524288.append slice121_786432))

private theorem slice122_0 : BitSieve.Slice trialDivisors layout 122 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_262144 : BitSieve.Slice trialDivisors layout 122 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_524288 : BitSieve.Slice trialDivisors layout 122 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_786432 : BitSieve.Slice trialDivisors layout 122 786432 233403 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask122 : layout.CheckedRange 122 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1019835) (by decide +kernel) ((slice122_0.append slice122_262144).append (slice122_524288.append slice122_786432))

private theorem slice123_0 : BitSieve.Slice trialDivisors layout 123 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_262144 : BitSieve.Slice trialDivisors layout 123 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_524288 : BitSieve.Slice trialDivisors layout 123 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_786432 : BitSieve.Slice trialDivisors layout 123 786432 234423 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask123 : layout.CheckedRange 123 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1020855) (by decide +kernel) ((slice123_0.append slice123_262144).append (slice123_524288.append slice123_786432))

private theorem slice124_0 : BitSieve.Slice trialDivisors layout 124 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_262144 : BitSieve.Slice trialDivisors layout 124 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_524288 : BitSieve.Slice trialDivisors layout 124 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_786432 : BitSieve.Slice trialDivisors layout 124 786432 235444 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask124 : layout.CheckedRange 124 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1021876) (by decide +kernel) ((slice124_0.append slice124_262144).append (slice124_524288.append slice124_786432))

private theorem slice125_0 : BitSieve.Slice trialDivisors layout 125 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_262144 : BitSieve.Slice trialDivisors layout 125 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_524288 : BitSieve.Slice trialDivisors layout 125 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_786432 : BitSieve.Slice trialDivisors layout 125 786432 236466 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask125 : layout.CheckedRange 125 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1022898) (by decide +kernel) ((slice125_0.append slice125_262144).append (slice125_524288.append slice125_786432))

private theorem slice126_0 : BitSieve.Slice trialDivisors layout 126 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_262144 : BitSieve.Slice trialDivisors layout 126 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_524288 : BitSieve.Slice trialDivisors layout 126 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_786432 : BitSieve.Slice trialDivisors layout 126 786432 237488 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask126 : layout.CheckedRange 126 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1023920) (by decide +kernel) ((slice126_0.append slice126_262144).append (slice126_524288.append slice126_786432))

private theorem slice127_0 : BitSieve.Slice trialDivisors layout 127 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_262144 : BitSieve.Slice trialDivisors layout 127 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_524288 : BitSieve.Slice trialDivisors layout 127 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_786432 : BitSieve.Slice trialDivisors layout 127 786432 238513 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask127 : layout.CheckedRange 127 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1024945) (by decide +kernel) ((slice127_0.append slice127_262144).append (slice127_524288.append slice127_786432))

theorem windowRange120 : layout.CheckedRange 120 8 :=
  (((mask120.append mask121).append (mask122.append mask123)).append ((mask124.append mask125).append (mask126.append mask127)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart33
