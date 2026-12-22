module

public import Supplement.SelectedHistogramPrimePart22Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart22

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice24_0 : BitSieve.Slice trialDivisors layout 24 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_16384 : BitSieve.Slice trialDivisors layout 24 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_32768 : BitSieve.Slice trialDivisors layout 24 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_49152 : BitSieve.Slice trialDivisors layout 24 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_65536 : BitSieve.Slice trialDivisors layout 24 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_81920 : BitSieve.Slice trialDivisors layout 24 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_98304 : BitSieve.Slice trialDivisors layout 24 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_114688 : BitSieve.Slice trialDivisors layout 24 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_131072 : BitSieve.Slice trialDivisors layout 24 131072 6397 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask24 : layout.CheckedRange 24 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 137469) (by decide +kernel) (((slice24_0.append slice24_16384).append (slice24_32768.append slice24_49152)).append ((slice24_65536.append slice24_81920).append (slice24_98304.append (slice24_114688.append slice24_131072))))

private theorem slice25_0 : BitSieve.Slice trialDivisors layout 25 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_16384 : BitSieve.Slice trialDivisors layout 25 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_32768 : BitSieve.Slice trialDivisors layout 25 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_49152 : BitSieve.Slice trialDivisors layout 25 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_65536 : BitSieve.Slice trialDivisors layout 25 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_81920 : BitSieve.Slice trialDivisors layout 25 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_98304 : BitSieve.Slice trialDivisors layout 25 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_114688 : BitSieve.Slice trialDivisors layout 25 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_131072 : BitSieve.Slice trialDivisors layout 25 131072 6535 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask25 : layout.CheckedRange 25 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 137607) (by decide +kernel) (((slice25_0.append slice25_16384).append (slice25_32768.append slice25_49152)).append ((slice25_65536.append slice25_81920).append (slice25_98304.append (slice25_114688.append slice25_131072))))

private theorem slice26_0 : BitSieve.Slice trialDivisors layout 26 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_16384 : BitSieve.Slice trialDivisors layout 26 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_32768 : BitSieve.Slice trialDivisors layout 26 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_49152 : BitSieve.Slice trialDivisors layout 26 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_65536 : BitSieve.Slice trialDivisors layout 26 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_81920 : BitSieve.Slice trialDivisors layout 26 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_98304 : BitSieve.Slice trialDivisors layout 26 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_114688 : BitSieve.Slice trialDivisors layout 26 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_131072 : BitSieve.Slice trialDivisors layout 26 131072 6672 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask26 : layout.CheckedRange 26 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 137744) (by decide +kernel) (((slice26_0.append slice26_16384).append (slice26_32768.append slice26_49152)).append ((slice26_65536.append slice26_81920).append (slice26_98304.append (slice26_114688.append slice26_131072))))

private theorem slice27_0 : BitSieve.Slice trialDivisors layout 27 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_16384 : BitSieve.Slice trialDivisors layout 27 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_32768 : BitSieve.Slice trialDivisors layout 27 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_49152 : BitSieve.Slice trialDivisors layout 27 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_65536 : BitSieve.Slice trialDivisors layout 27 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_81920 : BitSieve.Slice trialDivisors layout 27 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_98304 : BitSieve.Slice trialDivisors layout 27 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_114688 : BitSieve.Slice trialDivisors layout 27 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_131072 : BitSieve.Slice trialDivisors layout 27 131072 6810 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask27 : layout.CheckedRange 27 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 137882) (by decide +kernel) (((slice27_0.append slice27_16384).append (slice27_32768.append slice27_49152)).append ((slice27_65536.append slice27_81920).append (slice27_98304.append (slice27_114688.append slice27_131072))))

private theorem slice28_0 : BitSieve.Slice trialDivisors layout 28 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_16384 : BitSieve.Slice trialDivisors layout 28 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_32768 : BitSieve.Slice trialDivisors layout 28 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_49152 : BitSieve.Slice trialDivisors layout 28 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_65536 : BitSieve.Slice trialDivisors layout 28 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_81920 : BitSieve.Slice trialDivisors layout 28 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_98304 : BitSieve.Slice trialDivisors layout 28 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_114688 : BitSieve.Slice trialDivisors layout 28 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_131072 : BitSieve.Slice trialDivisors layout 28 131072 6947 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask28 : layout.CheckedRange 28 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 138019) (by decide +kernel) (((slice28_0.append slice28_16384).append (slice28_32768.append slice28_49152)).append ((slice28_65536.append slice28_81920).append (slice28_98304.append (slice28_114688.append slice28_131072))))

private theorem slice29_0 : BitSieve.Slice trialDivisors layout 29 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_16384 : BitSieve.Slice trialDivisors layout 29 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_32768 : BitSieve.Slice trialDivisors layout 29 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_49152 : BitSieve.Slice trialDivisors layout 29 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_65536 : BitSieve.Slice trialDivisors layout 29 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_81920 : BitSieve.Slice trialDivisors layout 29 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_98304 : BitSieve.Slice trialDivisors layout 29 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_114688 : BitSieve.Slice trialDivisors layout 29 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_131072 : BitSieve.Slice trialDivisors layout 29 131072 7086 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask29 : layout.CheckedRange 29 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 138158) (by decide +kernel) (((slice29_0.append slice29_16384).append (slice29_32768.append slice29_49152)).append ((slice29_65536.append slice29_81920).append (slice29_98304.append (slice29_114688.append slice29_131072))))

private theorem slice30_0 : BitSieve.Slice trialDivisors layout 30 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_16384 : BitSieve.Slice trialDivisors layout 30 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_32768 : BitSieve.Slice trialDivisors layout 30 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_49152 : BitSieve.Slice trialDivisors layout 30 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_65536 : BitSieve.Slice trialDivisors layout 30 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_81920 : BitSieve.Slice trialDivisors layout 30 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_98304 : BitSieve.Slice trialDivisors layout 30 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_114688 : BitSieve.Slice trialDivisors layout 30 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_131072 : BitSieve.Slice trialDivisors layout 30 131072 7224 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask30 : layout.CheckedRange 30 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 138296) (by decide +kernel) (((slice30_0.append slice30_16384).append (slice30_32768.append slice30_49152)).append ((slice30_65536.append slice30_81920).append (slice30_98304.append (slice30_114688.append slice30_131072))))

private theorem slice31_0 : BitSieve.Slice trialDivisors layout 31 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_16384 : BitSieve.Slice trialDivisors layout 31 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_32768 : BitSieve.Slice trialDivisors layout 31 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_49152 : BitSieve.Slice trialDivisors layout 31 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_65536 : BitSieve.Slice trialDivisors layout 31 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_81920 : BitSieve.Slice trialDivisors layout 31 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_98304 : BitSieve.Slice trialDivisors layout 31 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_114688 : BitSieve.Slice trialDivisors layout 31 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_131072 : BitSieve.Slice trialDivisors layout 31 131072 7362 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask31 : layout.CheckedRange 31 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 138434) (by decide +kernel) (((slice31_0.append slice31_16384).append (slice31_32768.append slice31_49152)).append ((slice31_65536.append slice31_81920).append (slice31_98304.append (slice31_114688.append slice31_131072))))

theorem windowRange24 : layout.CheckedRange 24 8 :=
  (((mask24.append mask25).append (mask26.append mask27)).append ((mask28.append mask29).append (mask30.append mask31)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart22
