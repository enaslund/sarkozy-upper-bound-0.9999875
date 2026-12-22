module

public import Supplement.SelectedHistogramPrimePart22Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart22

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice48_0 : BitSieve.Slice trialDivisors layout 48 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_16384 : BitSieve.Slice trialDivisors layout 48 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_32768 : BitSieve.Slice trialDivisors layout 48 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_49152 : BitSieve.Slice trialDivisors layout 48 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_65536 : BitSieve.Slice trialDivisors layout 48 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_81920 : BitSieve.Slice trialDivisors layout 48 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_98304 : BitSieve.Slice trialDivisors layout 48 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_114688 : BitSieve.Slice trialDivisors layout 48 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_131072 : BitSieve.Slice trialDivisors layout 48 131072 9734 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask48 : layout.CheckedRange 48 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 140806) (by decide +kernel) (((slice48_0.append slice48_16384).append (slice48_32768.append slice48_49152)).append ((slice48_65536.append slice48_81920).append (slice48_98304.append (slice48_114688.append slice48_131072))))

private theorem slice49_0 : BitSieve.Slice trialDivisors layout 49 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_16384 : BitSieve.Slice trialDivisors layout 49 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_32768 : BitSieve.Slice trialDivisors layout 49 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_49152 : BitSieve.Slice trialDivisors layout 49 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_65536 : BitSieve.Slice trialDivisors layout 49 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_81920 : BitSieve.Slice trialDivisors layout 49 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_98304 : BitSieve.Slice trialDivisors layout 49 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_114688 : BitSieve.Slice trialDivisors layout 49 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_131072 : BitSieve.Slice trialDivisors layout 49 131072 9875 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask49 : layout.CheckedRange 49 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 140947) (by decide +kernel) (((slice49_0.append slice49_16384).append (slice49_32768.append slice49_49152)).append ((slice49_65536.append slice49_81920).append (slice49_98304.append (slice49_114688.append slice49_131072))))

private theorem slice50_0 : BitSieve.Slice trialDivisors layout 50 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_16384 : BitSieve.Slice trialDivisors layout 50 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_32768 : BitSieve.Slice trialDivisors layout 50 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_49152 : BitSieve.Slice trialDivisors layout 50 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_65536 : BitSieve.Slice trialDivisors layout 50 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_81920 : BitSieve.Slice trialDivisors layout 50 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_98304 : BitSieve.Slice trialDivisors layout 50 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_114688 : BitSieve.Slice trialDivisors layout 50 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_131072 : BitSieve.Slice trialDivisors layout 50 131072 10016 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask50 : layout.CheckedRange 50 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 141088) (by decide +kernel) (((slice50_0.append slice50_16384).append (slice50_32768.append slice50_49152)).append ((slice50_65536.append slice50_81920).append (slice50_98304.append (slice50_114688.append slice50_131072))))

private theorem slice51_0 : BitSieve.Slice trialDivisors layout 51 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_16384 : BitSieve.Slice trialDivisors layout 51 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_32768 : BitSieve.Slice trialDivisors layout 51 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_49152 : BitSieve.Slice trialDivisors layout 51 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_65536 : BitSieve.Slice trialDivisors layout 51 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_81920 : BitSieve.Slice trialDivisors layout 51 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_98304 : BitSieve.Slice trialDivisors layout 51 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_114688 : BitSieve.Slice trialDivisors layout 51 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_131072 : BitSieve.Slice trialDivisors layout 51 131072 10158 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask51 : layout.CheckedRange 51 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 141230) (by decide +kernel) (((slice51_0.append slice51_16384).append (slice51_32768.append slice51_49152)).append ((slice51_65536.append slice51_81920).append (slice51_98304.append (slice51_114688.append slice51_131072))))

private theorem slice52_0 : BitSieve.Slice trialDivisors layout 52 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_16384 : BitSieve.Slice trialDivisors layout 52 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_32768 : BitSieve.Slice trialDivisors layout 52 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_49152 : BitSieve.Slice trialDivisors layout 52 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_65536 : BitSieve.Slice trialDivisors layout 52 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_81920 : BitSieve.Slice trialDivisors layout 52 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_98304 : BitSieve.Slice trialDivisors layout 52 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_114688 : BitSieve.Slice trialDivisors layout 52 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_131072 : BitSieve.Slice trialDivisors layout 52 131072 10298 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask52 : layout.CheckedRange 52 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 141370) (by decide +kernel) (((slice52_0.append slice52_16384).append (slice52_32768.append slice52_49152)).append ((slice52_65536.append slice52_81920).append (slice52_98304.append (slice52_114688.append slice52_131072))))

private theorem slice53_0 : BitSieve.Slice trialDivisors layout 53 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_16384 : BitSieve.Slice trialDivisors layout 53 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_32768 : BitSieve.Slice trialDivisors layout 53 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_49152 : BitSieve.Slice trialDivisors layout 53 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_65536 : BitSieve.Slice trialDivisors layout 53 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_81920 : BitSieve.Slice trialDivisors layout 53 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_98304 : BitSieve.Slice trialDivisors layout 53 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_114688 : BitSieve.Slice trialDivisors layout 53 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_131072 : BitSieve.Slice trialDivisors layout 53 131072 10440 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask53 : layout.CheckedRange 53 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 141512) (by decide +kernel) (((slice53_0.append slice53_16384).append (slice53_32768.append slice53_49152)).append ((slice53_65536.append slice53_81920).append (slice53_98304.append (slice53_114688.append slice53_131072))))

private theorem slice54_0 : BitSieve.Slice trialDivisors layout 54 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_16384 : BitSieve.Slice trialDivisors layout 54 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_32768 : BitSieve.Slice trialDivisors layout 54 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_49152 : BitSieve.Slice trialDivisors layout 54 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_65536 : BitSieve.Slice trialDivisors layout 54 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_81920 : BitSieve.Slice trialDivisors layout 54 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_98304 : BitSieve.Slice trialDivisors layout 54 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_114688 : BitSieve.Slice trialDivisors layout 54 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_131072 : BitSieve.Slice trialDivisors layout 54 131072 10582 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask54 : layout.CheckedRange 54 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 141654) (by decide +kernel) (((slice54_0.append slice54_16384).append (slice54_32768.append slice54_49152)).append ((slice54_65536.append slice54_81920).append (slice54_98304.append (slice54_114688.append slice54_131072))))

private theorem slice55_0 : BitSieve.Slice trialDivisors layout 55 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_16384 : BitSieve.Slice trialDivisors layout 55 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_32768 : BitSieve.Slice trialDivisors layout 55 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_49152 : BitSieve.Slice trialDivisors layout 55 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_65536 : BitSieve.Slice trialDivisors layout 55 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_81920 : BitSieve.Slice trialDivisors layout 55 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_98304 : BitSieve.Slice trialDivisors layout 55 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_114688 : BitSieve.Slice trialDivisors layout 55 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_131072 : BitSieve.Slice trialDivisors layout 55 131072 10723 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask55 : layout.CheckedRange 55 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 141795) (by decide +kernel) (((slice55_0.append slice55_16384).append (slice55_32768.append slice55_49152)).append ((slice55_65536.append slice55_81920).append (slice55_98304.append (slice55_114688.append slice55_131072))))

theorem windowRange48 : layout.CheckedRange 48 8 :=
  (((mask48.append mask49).append (mask50.append mask51)).append ((mask52.append mask53).append (mask54.append mask55)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart22
