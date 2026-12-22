module

public import Supplement.SelectedHistogramPrimePart34Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart34

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice40_0 : BitSieve.Slice trialDivisors layout 40 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_262144 : BitSieve.Slice trialDivisors layout 40 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_524288 : BitSieve.Slice trialDivisors layout 40 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_786432 : BitSieve.Slice trialDivisors layout 40 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_1048576 : BitSieve.Slice trialDivisors layout 40 1048576 68367 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask40 : layout.CheckedRange 40 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1116943) (by decide +kernel) ((slice40_0.append slice40_262144).append (slice40_524288.append (slice40_786432.append slice40_1048576)))

private theorem slice41_0 : BitSieve.Slice trialDivisors layout 41 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_262144 : BitSieve.Slice trialDivisors layout 41 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_524288 : BitSieve.Slice trialDivisors layout 41 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_786432 : BitSieve.Slice trialDivisors layout 41 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_1048576 : BitSieve.Slice trialDivisors layout 41 1048576 69484 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask41 : layout.CheckedRange 41 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1118060) (by decide +kernel) ((slice41_0.append slice41_262144).append (slice41_524288.append (slice41_786432.append slice41_1048576)))

private theorem slice42_0 : BitSieve.Slice trialDivisors layout 42 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_262144 : BitSieve.Slice trialDivisors layout 42 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_524288 : BitSieve.Slice trialDivisors layout 42 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_786432 : BitSieve.Slice trialDivisors layout 42 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_1048576 : BitSieve.Slice trialDivisors layout 42 1048576 70602 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask42 : layout.CheckedRange 42 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1119178) (by decide +kernel) ((slice42_0.append slice42_262144).append (slice42_524288.append (slice42_786432.append slice42_1048576)))

private theorem slice43_0 : BitSieve.Slice trialDivisors layout 43 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_262144 : BitSieve.Slice trialDivisors layout 43 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_524288 : BitSieve.Slice trialDivisors layout 43 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_786432 : BitSieve.Slice trialDivisors layout 43 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_1048576 : BitSieve.Slice trialDivisors layout 43 1048576 71721 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask43 : layout.CheckedRange 43 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1120297) (by decide +kernel) ((slice43_0.append slice43_262144).append (slice43_524288.append (slice43_786432.append slice43_1048576)))

private theorem slice44_0 : BitSieve.Slice trialDivisors layout 44 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_262144 : BitSieve.Slice trialDivisors layout 44 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_524288 : BitSieve.Slice trialDivisors layout 44 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_786432 : BitSieve.Slice trialDivisors layout 44 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_1048576 : BitSieve.Slice trialDivisors layout 44 1048576 72842 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask44 : layout.CheckedRange 44 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1121418) (by decide +kernel) ((slice44_0.append slice44_262144).append (slice44_524288.append (slice44_786432.append slice44_1048576)))

private theorem slice45_0 : BitSieve.Slice trialDivisors layout 45 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_262144 : BitSieve.Slice trialDivisors layout 45 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_524288 : BitSieve.Slice trialDivisors layout 45 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_786432 : BitSieve.Slice trialDivisors layout 45 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_1048576 : BitSieve.Slice trialDivisors layout 45 1048576 73963 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask45 : layout.CheckedRange 45 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1122539) (by decide +kernel) ((slice45_0.append slice45_262144).append (slice45_524288.append (slice45_786432.append slice45_1048576)))

private theorem slice46_0 : BitSieve.Slice trialDivisors layout 46 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_262144 : BitSieve.Slice trialDivisors layout 46 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_524288 : BitSieve.Slice trialDivisors layout 46 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_786432 : BitSieve.Slice trialDivisors layout 46 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_1048576 : BitSieve.Slice trialDivisors layout 46 1048576 75085 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask46 : layout.CheckedRange 46 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1123661) (by decide +kernel) ((slice46_0.append slice46_262144).append (slice46_524288.append (slice46_786432.append slice46_1048576)))

private theorem slice47_0 : BitSieve.Slice trialDivisors layout 47 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_262144 : BitSieve.Slice trialDivisors layout 47 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_524288 : BitSieve.Slice trialDivisors layout 47 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_786432 : BitSieve.Slice trialDivisors layout 47 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_1048576 : BitSieve.Slice trialDivisors layout 47 1048576 76209 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask47 : layout.CheckedRange 47 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1124785) (by decide +kernel) ((slice47_0.append slice47_262144).append (slice47_524288.append (slice47_786432.append slice47_1048576)))

theorem windowRange40 : layout.CheckedRange 40 8 :=
  (((mask40.append mask41).append (mask42.append mask43)).append ((mask44.append mask45).append (mask46.append mask47)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart34
