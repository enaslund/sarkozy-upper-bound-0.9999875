module

public import Supplement.SelectedHistogramPrimePart24Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart24

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice88_0 : BitSieve.Slice trialDivisors layout 88 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_16384 : BitSieve.Slice trialDivisors layout 88 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_32768 : BitSieve.Slice trialDivisors layout 88 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_49152 : BitSieve.Slice trialDivisors layout 88 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_65536 : BitSieve.Slice trialDivisors layout 88 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_81920 : BitSieve.Slice trialDivisors layout 88 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_98304 : BitSieve.Slice trialDivisors layout 88 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_114688 : BitSieve.Slice trialDivisors layout 88 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_131072 : BitSieve.Slice trialDivisors layout 88 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_147456 : BitSieve.Slice trialDivisors layout 88 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_163840 : BitSieve.Slice trialDivisors layout 88 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_180224 : BitSieve.Slice trialDivisors layout 88 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_196608 : BitSieve.Slice trialDivisors layout 88 196608 10490 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask88 : layout.CheckedRange 88 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 207098) (by decide +kernel) (((slice88_0.append (slice88_16384.append slice88_32768)).append (slice88_49152.append (slice88_65536.append slice88_81920))).append ((slice88_98304.append (slice88_114688.append slice88_131072)).append ((slice88_147456.append slice88_163840).append (slice88_180224.append slice88_196608))))

private theorem slice89_0 : BitSieve.Slice trialDivisors layout 89 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_16384 : BitSieve.Slice trialDivisors layout 89 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_32768 : BitSieve.Slice trialDivisors layout 89 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_49152 : BitSieve.Slice trialDivisors layout 89 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_65536 : BitSieve.Slice trialDivisors layout 89 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_81920 : BitSieve.Slice trialDivisors layout 89 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_98304 : BitSieve.Slice trialDivisors layout 89 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_114688 : BitSieve.Slice trialDivisors layout 89 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_131072 : BitSieve.Slice trialDivisors layout 89 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_147456 : BitSieve.Slice trialDivisors layout 89 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_163840 : BitSieve.Slice trialDivisors layout 89 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_180224 : BitSieve.Slice trialDivisors layout 89 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_196608 : BitSieve.Slice trialDivisors layout 89 196608 10698 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask89 : layout.CheckedRange 89 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 207306) (by decide +kernel) (((slice89_0.append (slice89_16384.append slice89_32768)).append (slice89_49152.append (slice89_65536.append slice89_81920))).append ((slice89_98304.append (slice89_114688.append slice89_131072)).append ((slice89_147456.append slice89_163840).append (slice89_180224.append slice89_196608))))

private theorem slice90_0 : BitSieve.Slice trialDivisors layout 90 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_16384 : BitSieve.Slice trialDivisors layout 90 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_32768 : BitSieve.Slice trialDivisors layout 90 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_49152 : BitSieve.Slice trialDivisors layout 90 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_65536 : BitSieve.Slice trialDivisors layout 90 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_81920 : BitSieve.Slice trialDivisors layout 90 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_98304 : BitSieve.Slice trialDivisors layout 90 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_114688 : BitSieve.Slice trialDivisors layout 90 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_131072 : BitSieve.Slice trialDivisors layout 90 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_147456 : BitSieve.Slice trialDivisors layout 90 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_163840 : BitSieve.Slice trialDivisors layout 90 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_180224 : BitSieve.Slice trialDivisors layout 90 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_196608 : BitSieve.Slice trialDivisors layout 90 196608 10904 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask90 : layout.CheckedRange 90 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 207512) (by decide +kernel) (((slice90_0.append (slice90_16384.append slice90_32768)).append (slice90_49152.append (slice90_65536.append slice90_81920))).append ((slice90_98304.append (slice90_114688.append slice90_131072)).append ((slice90_147456.append slice90_163840).append (slice90_180224.append slice90_196608))))

private theorem slice91_0 : BitSieve.Slice trialDivisors layout 91 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_16384 : BitSieve.Slice trialDivisors layout 91 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_32768 : BitSieve.Slice trialDivisors layout 91 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_49152 : BitSieve.Slice trialDivisors layout 91 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_65536 : BitSieve.Slice trialDivisors layout 91 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_81920 : BitSieve.Slice trialDivisors layout 91 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_98304 : BitSieve.Slice trialDivisors layout 91 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_114688 : BitSieve.Slice trialDivisors layout 91 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_131072 : BitSieve.Slice trialDivisors layout 91 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_147456 : BitSieve.Slice trialDivisors layout 91 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_163840 : BitSieve.Slice trialDivisors layout 91 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_180224 : BitSieve.Slice trialDivisors layout 91 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_196608 : BitSieve.Slice trialDivisors layout 91 196608 11112 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask91 : layout.CheckedRange 91 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 207720) (by decide +kernel) (((slice91_0.append (slice91_16384.append slice91_32768)).append (slice91_49152.append (slice91_65536.append slice91_81920))).append ((slice91_98304.append (slice91_114688.append slice91_131072)).append ((slice91_147456.append slice91_163840).append (slice91_180224.append slice91_196608))))

private theorem slice92_0 : BitSieve.Slice trialDivisors layout 92 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_16384 : BitSieve.Slice trialDivisors layout 92 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_32768 : BitSieve.Slice trialDivisors layout 92 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_49152 : BitSieve.Slice trialDivisors layout 92 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_65536 : BitSieve.Slice trialDivisors layout 92 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_81920 : BitSieve.Slice trialDivisors layout 92 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_98304 : BitSieve.Slice trialDivisors layout 92 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_114688 : BitSieve.Slice trialDivisors layout 92 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_131072 : BitSieve.Slice trialDivisors layout 92 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_147456 : BitSieve.Slice trialDivisors layout 92 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_163840 : BitSieve.Slice trialDivisors layout 92 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_180224 : BitSieve.Slice trialDivisors layout 92 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_196608 : BitSieve.Slice trialDivisors layout 92 196608 11320 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask92 : layout.CheckedRange 92 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 207928) (by decide +kernel) (((slice92_0.append (slice92_16384.append slice92_32768)).append (slice92_49152.append (slice92_65536.append slice92_81920))).append ((slice92_98304.append (slice92_114688.append slice92_131072)).append ((slice92_147456.append slice92_163840).append (slice92_180224.append slice92_196608))))

private theorem slice93_0 : BitSieve.Slice trialDivisors layout 93 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_16384 : BitSieve.Slice trialDivisors layout 93 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_32768 : BitSieve.Slice trialDivisors layout 93 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_49152 : BitSieve.Slice trialDivisors layout 93 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_65536 : BitSieve.Slice trialDivisors layout 93 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_81920 : BitSieve.Slice trialDivisors layout 93 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_98304 : BitSieve.Slice trialDivisors layout 93 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_114688 : BitSieve.Slice trialDivisors layout 93 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_131072 : BitSieve.Slice trialDivisors layout 93 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_147456 : BitSieve.Slice trialDivisors layout 93 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_163840 : BitSieve.Slice trialDivisors layout 93 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_180224 : BitSieve.Slice trialDivisors layout 93 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_196608 : BitSieve.Slice trialDivisors layout 93 196608 11528 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask93 : layout.CheckedRange 93 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 208136) (by decide +kernel) (((slice93_0.append (slice93_16384.append slice93_32768)).append (slice93_49152.append (slice93_65536.append slice93_81920))).append ((slice93_98304.append (slice93_114688.append slice93_131072)).append ((slice93_147456.append slice93_163840).append (slice93_180224.append slice93_196608))))

private theorem slice94_0 : BitSieve.Slice trialDivisors layout 94 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_16384 : BitSieve.Slice trialDivisors layout 94 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_32768 : BitSieve.Slice trialDivisors layout 94 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_49152 : BitSieve.Slice trialDivisors layout 94 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_65536 : BitSieve.Slice trialDivisors layout 94 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_81920 : BitSieve.Slice trialDivisors layout 94 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_98304 : BitSieve.Slice trialDivisors layout 94 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_114688 : BitSieve.Slice trialDivisors layout 94 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_131072 : BitSieve.Slice trialDivisors layout 94 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_147456 : BitSieve.Slice trialDivisors layout 94 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_163840 : BitSieve.Slice trialDivisors layout 94 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_180224 : BitSieve.Slice trialDivisors layout 94 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_196608 : BitSieve.Slice trialDivisors layout 94 196608 11736 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask94 : layout.CheckedRange 94 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 208344) (by decide +kernel) (((slice94_0.append (slice94_16384.append slice94_32768)).append (slice94_49152.append (slice94_65536.append slice94_81920))).append ((slice94_98304.append (slice94_114688.append slice94_131072)).append ((slice94_147456.append slice94_163840).append (slice94_180224.append slice94_196608))))

private theorem slice95_0 : BitSieve.Slice trialDivisors layout 95 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_16384 : BitSieve.Slice trialDivisors layout 95 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_32768 : BitSieve.Slice trialDivisors layout 95 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_49152 : BitSieve.Slice trialDivisors layout 95 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_65536 : BitSieve.Slice trialDivisors layout 95 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_81920 : BitSieve.Slice trialDivisors layout 95 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_98304 : BitSieve.Slice trialDivisors layout 95 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_114688 : BitSieve.Slice trialDivisors layout 95 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_131072 : BitSieve.Slice trialDivisors layout 95 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_147456 : BitSieve.Slice trialDivisors layout 95 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_163840 : BitSieve.Slice trialDivisors layout 95 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_180224 : BitSieve.Slice trialDivisors layout 95 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_196608 : BitSieve.Slice trialDivisors layout 95 196608 11945 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask95 : layout.CheckedRange 95 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 208553) (by decide +kernel) (((slice95_0.append (slice95_16384.append slice95_32768)).append (slice95_49152.append (slice95_65536.append slice95_81920))).append ((slice95_98304.append (slice95_114688.append slice95_131072)).append ((slice95_147456.append slice95_163840).append (slice95_180224.append slice95_196608))))

theorem windowRange88 : layout.CheckedRange 88 8 :=
  (((mask88.append mask89).append (mask90.append mask91)).append ((mask92.append mask93).append (mask94.append mask95)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart24
