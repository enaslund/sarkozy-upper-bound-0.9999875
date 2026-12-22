module

public import Supplement.SelectedHistogramPrimePart23Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart23

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice8_0 : BitSieve.Slice trialDivisors layout 8 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_16384 : BitSieve.Slice trialDivisors layout 8 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_32768 : BitSieve.Slice trialDivisors layout 8 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_49152 : BitSieve.Slice trialDivisors layout 8 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_65536 : BitSieve.Slice trialDivisors layout 8 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_81920 : BitSieve.Slice trialDivisors layout 8 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_98304 : BitSieve.Slice trialDivisors layout 8 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_114688 : BitSieve.Slice trialDivisors layout 8 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_131072 : BitSieve.Slice trialDivisors layout 8 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_147456 : BitSieve.Slice trialDivisors layout 8 147456 13370 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask8 : layout.CheckedRange 8 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 160826) (by decide +kernel) (((slice8_0.append slice8_16384).append (slice8_32768.append (slice8_49152.append slice8_65536))).append ((slice8_81920.append slice8_98304).append (slice8_114688.append (slice8_131072.append slice8_147456))))

private theorem slice9_0 : BitSieve.Slice trialDivisors layout 9 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_16384 : BitSieve.Slice trialDivisors layout 9 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_32768 : BitSieve.Slice trialDivisors layout 9 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_49152 : BitSieve.Slice trialDivisors layout 9 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_65536 : BitSieve.Slice trialDivisors layout 9 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_81920 : BitSieve.Slice trialDivisors layout 9 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_98304 : BitSieve.Slice trialDivisors layout 9 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_114688 : BitSieve.Slice trialDivisors layout 9 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_131072 : BitSieve.Slice trialDivisors layout 9 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_147456 : BitSieve.Slice trialDivisors layout 9 147456 13530 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask9 : layout.CheckedRange 9 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 160986) (by decide +kernel) (((slice9_0.append slice9_16384).append (slice9_32768.append (slice9_49152.append slice9_65536))).append ((slice9_81920.append slice9_98304).append (slice9_114688.append (slice9_131072.append slice9_147456))))

private theorem slice10_0 : BitSieve.Slice trialDivisors layout 10 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_16384 : BitSieve.Slice trialDivisors layout 10 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_32768 : BitSieve.Slice trialDivisors layout 10 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_49152 : BitSieve.Slice trialDivisors layout 10 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_65536 : BitSieve.Slice trialDivisors layout 10 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_81920 : BitSieve.Slice trialDivisors layout 10 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_98304 : BitSieve.Slice trialDivisors layout 10 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_114688 : BitSieve.Slice trialDivisors layout 10 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_131072 : BitSieve.Slice trialDivisors layout 10 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_147456 : BitSieve.Slice trialDivisors layout 10 147456 13692 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask10 : layout.CheckedRange 10 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 161148) (by decide +kernel) (((slice10_0.append slice10_16384).append (slice10_32768.append (slice10_49152.append slice10_65536))).append ((slice10_81920.append slice10_98304).append (slice10_114688.append (slice10_131072.append slice10_147456))))

private theorem slice11_0 : BitSieve.Slice trialDivisors layout 11 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_16384 : BitSieve.Slice trialDivisors layout 11 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_32768 : BitSieve.Slice trialDivisors layout 11 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_49152 : BitSieve.Slice trialDivisors layout 11 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_65536 : BitSieve.Slice trialDivisors layout 11 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_81920 : BitSieve.Slice trialDivisors layout 11 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_98304 : BitSieve.Slice trialDivisors layout 11 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_114688 : BitSieve.Slice trialDivisors layout 11 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_131072 : BitSieve.Slice trialDivisors layout 11 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_147456 : BitSieve.Slice trialDivisors layout 11 147456 13852 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask11 : layout.CheckedRange 11 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 161308) (by decide +kernel) (((slice11_0.append slice11_16384).append (slice11_32768.append (slice11_49152.append slice11_65536))).append ((slice11_81920.append slice11_98304).append (slice11_114688.append (slice11_131072.append slice11_147456))))

private theorem slice12_0 : BitSieve.Slice trialDivisors layout 12 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_16384 : BitSieve.Slice trialDivisors layout 12 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_32768 : BitSieve.Slice trialDivisors layout 12 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_49152 : BitSieve.Slice trialDivisors layout 12 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_65536 : BitSieve.Slice trialDivisors layout 12 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_81920 : BitSieve.Slice trialDivisors layout 12 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_98304 : BitSieve.Slice trialDivisors layout 12 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_114688 : BitSieve.Slice trialDivisors layout 12 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_131072 : BitSieve.Slice trialDivisors layout 12 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_147456 : BitSieve.Slice trialDivisors layout 12 147456 14014 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask12 : layout.CheckedRange 12 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 161470) (by decide +kernel) (((slice12_0.append slice12_16384).append (slice12_32768.append (slice12_49152.append slice12_65536))).append ((slice12_81920.append slice12_98304).append (slice12_114688.append (slice12_131072.append slice12_147456))))

private theorem slice13_0 : BitSieve.Slice trialDivisors layout 13 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_16384 : BitSieve.Slice trialDivisors layout 13 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_32768 : BitSieve.Slice trialDivisors layout 13 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_49152 : BitSieve.Slice trialDivisors layout 13 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_65536 : BitSieve.Slice trialDivisors layout 13 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_81920 : BitSieve.Slice trialDivisors layout 13 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_98304 : BitSieve.Slice trialDivisors layout 13 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_114688 : BitSieve.Slice trialDivisors layout 13 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_131072 : BitSieve.Slice trialDivisors layout 13 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_147456 : BitSieve.Slice trialDivisors layout 13 147456 14175 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask13 : layout.CheckedRange 13 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 161631) (by decide +kernel) (((slice13_0.append slice13_16384).append (slice13_32768.append (slice13_49152.append slice13_65536))).append ((slice13_81920.append slice13_98304).append (slice13_114688.append (slice13_131072.append slice13_147456))))

private theorem slice14_0 : BitSieve.Slice trialDivisors layout 14 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_16384 : BitSieve.Slice trialDivisors layout 14 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_32768 : BitSieve.Slice trialDivisors layout 14 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_49152 : BitSieve.Slice trialDivisors layout 14 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_65536 : BitSieve.Slice trialDivisors layout 14 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_81920 : BitSieve.Slice trialDivisors layout 14 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_98304 : BitSieve.Slice trialDivisors layout 14 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_114688 : BitSieve.Slice trialDivisors layout 14 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_131072 : BitSieve.Slice trialDivisors layout 14 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_147456 : BitSieve.Slice trialDivisors layout 14 147456 14337 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask14 : layout.CheckedRange 14 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 161793) (by decide +kernel) (((slice14_0.append slice14_16384).append (slice14_32768.append (slice14_49152.append slice14_65536))).append ((slice14_81920.append slice14_98304).append (slice14_114688.append (slice14_131072.append slice14_147456))))

private theorem slice15_0 : BitSieve.Slice trialDivisors layout 15 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_16384 : BitSieve.Slice trialDivisors layout 15 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_32768 : BitSieve.Slice trialDivisors layout 15 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_49152 : BitSieve.Slice trialDivisors layout 15 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_65536 : BitSieve.Slice trialDivisors layout 15 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_81920 : BitSieve.Slice trialDivisors layout 15 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_98304 : BitSieve.Slice trialDivisors layout 15 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_114688 : BitSieve.Slice trialDivisors layout 15 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_131072 : BitSieve.Slice trialDivisors layout 15 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_147456 : BitSieve.Slice trialDivisors layout 15 147456 14498 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask15 : layout.CheckedRange 15 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 161954) (by decide +kernel) (((slice15_0.append slice15_16384).append (slice15_32768.append (slice15_49152.append slice15_65536))).append ((slice15_81920.append slice15_98304).append (slice15_114688.append (slice15_131072.append slice15_147456))))

theorem windowRange8 : layout.CheckedRange 8 8 :=
  (((mask8.append mask9).append (mask10.append mask11)).append ((mask12.append mask13).append (mask14.append mask15)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart23
