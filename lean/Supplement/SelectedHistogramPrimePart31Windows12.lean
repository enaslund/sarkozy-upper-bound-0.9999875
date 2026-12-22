module

public import Supplement.SelectedHistogramPrimePart31Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart31

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice96_0 : BitSieve.Slice trialDivisors layout 96 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_262144 : BitSieve.Slice trialDivisors layout 96 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_524288 : BitSieve.Slice trialDivisors layout 96 524288 178168 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask96 : layout.CheckedRange 96 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 702456) (by decide +kernel) (slice96_0.append (slice96_262144.append slice96_524288))

private theorem slice97_0 : BitSieve.Slice trialDivisors layout 97 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_262144 : BitSieve.Slice trialDivisors layout 97 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_524288 : BitSieve.Slice trialDivisors layout 97 524288 178871 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask97 : layout.CheckedRange 97 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 703159) (by decide +kernel) (slice97_0.append (slice97_262144.append slice97_524288))

private theorem slice98_0 : BitSieve.Slice trialDivisors layout 98 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_262144 : BitSieve.Slice trialDivisors layout 98 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_524288 : BitSieve.Slice trialDivisors layout 98 524288 179573 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask98 : layout.CheckedRange 98 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 703861) (by decide +kernel) (slice98_0.append (slice98_262144.append slice98_524288))

private theorem slice99_0 : BitSieve.Slice trialDivisors layout 99 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_262144 : BitSieve.Slice trialDivisors layout 99 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_524288 : BitSieve.Slice trialDivisors layout 99 524288 180278 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask99 : layout.CheckedRange 99 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 704566) (by decide +kernel) (slice99_0.append (slice99_262144.append slice99_524288))

private theorem slice100_0 : BitSieve.Slice trialDivisors layout 100 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_262144 : BitSieve.Slice trialDivisors layout 100 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_524288 : BitSieve.Slice trialDivisors layout 100 524288 180982 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask100 : layout.CheckedRange 100 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 705270) (by decide +kernel) (slice100_0.append (slice100_262144.append slice100_524288))

private theorem slice101_0 : BitSieve.Slice trialDivisors layout 101 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_262144 : BitSieve.Slice trialDivisors layout 101 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_524288 : BitSieve.Slice trialDivisors layout 101 524288 181687 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask101 : layout.CheckedRange 101 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 705975) (by decide +kernel) (slice101_0.append (slice101_262144.append slice101_524288))

private theorem slice102_0 : BitSieve.Slice trialDivisors layout 102 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_262144 : BitSieve.Slice trialDivisors layout 102 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_524288 : BitSieve.Slice trialDivisors layout 102 524288 182393 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask102 : layout.CheckedRange 102 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 706681) (by decide +kernel) (slice102_0.append (slice102_262144.append slice102_524288))

private theorem slice103_0 : BitSieve.Slice trialDivisors layout 103 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_262144 : BitSieve.Slice trialDivisors layout 103 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_524288 : BitSieve.Slice trialDivisors layout 103 524288 183100 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask103 : layout.CheckedRange 103 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 707388) (by decide +kernel) (slice103_0.append (slice103_262144.append slice103_524288))

theorem windowRange96 : layout.CheckedRange 96 8 :=
  (((mask96.append mask97).append (mask98.append mask99)).append ((mask100.append mask101).append (mask102.append mask103)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart31
