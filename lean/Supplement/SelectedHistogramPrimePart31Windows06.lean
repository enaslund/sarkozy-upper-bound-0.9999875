module

public import Supplement.SelectedHistogramPrimePart31Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart31

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice48_0 : BitSieve.Slice trialDivisors layout 48 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_262144 : BitSieve.Slice trialDivisors layout 48 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_524288 : BitSieve.Slice trialDivisors layout 48 524288 145262 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask48 : layout.CheckedRange 48 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 669550) (by decide +kernel) (slice48_0.append (slice48_262144.append slice48_524288))

private theorem slice49_0 : BitSieve.Slice trialDivisors layout 49 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_262144 : BitSieve.Slice trialDivisors layout 49 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_524288 : BitSieve.Slice trialDivisors layout 49 524288 145932 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask49 : layout.CheckedRange 49 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 670220) (by decide +kernel) (slice49_0.append (slice49_262144.append slice49_524288))

private theorem slice50_0 : BitSieve.Slice trialDivisors layout 50 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_262144 : BitSieve.Slice trialDivisors layout 50 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_524288 : BitSieve.Slice trialDivisors layout 50 524288 146603 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask50 : layout.CheckedRange 50 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 670891) (by decide +kernel) (slice50_0.append (slice50_262144.append slice50_524288))

private theorem slice51_0 : BitSieve.Slice trialDivisors layout 51 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_262144 : BitSieve.Slice trialDivisors layout 51 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_524288 : BitSieve.Slice trialDivisors layout 51 524288 147273 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask51 : layout.CheckedRange 51 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 671561) (by decide +kernel) (slice51_0.append (slice51_262144.append slice51_524288))

private theorem slice52_0 : BitSieve.Slice trialDivisors layout 52 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_262144 : BitSieve.Slice trialDivisors layout 52 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_524288 : BitSieve.Slice trialDivisors layout 52 524288 147944 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask52 : layout.CheckedRange 52 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 672232) (by decide +kernel) (slice52_0.append (slice52_262144.append slice52_524288))

private theorem slice53_0 : BitSieve.Slice trialDivisors layout 53 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_262144 : BitSieve.Slice trialDivisors layout 53 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_524288 : BitSieve.Slice trialDivisors layout 53 524288 148617 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask53 : layout.CheckedRange 53 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 672905) (by decide +kernel) (slice53_0.append (slice53_262144.append slice53_524288))

private theorem slice54_0 : BitSieve.Slice trialDivisors layout 54 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_262144 : BitSieve.Slice trialDivisors layout 54 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_524288 : BitSieve.Slice trialDivisors layout 54 524288 149290 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask54 : layout.CheckedRange 54 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 673578) (by decide +kernel) (slice54_0.append (slice54_262144.append slice54_524288))

private theorem slice55_0 : BitSieve.Slice trialDivisors layout 55 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_262144 : BitSieve.Slice trialDivisors layout 55 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_524288 : BitSieve.Slice trialDivisors layout 55 524288 149964 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask55 : layout.CheckedRange 55 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 674252) (by decide +kernel) (slice55_0.append (slice55_262144.append slice55_524288))

theorem windowRange48 : layout.CheckedRange 48 8 :=
  (((mask48.append mask49).append (mask50.append mask51)).append ((mask52.append mask53).append (mask54.append mask55)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart31
