module

public import Supplement.SelectedHistogramPrimePart24Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart24

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice96_0 : BitSieve.Slice trialDivisors layout 96 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_16384 : BitSieve.Slice trialDivisors layout 96 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_32768 : BitSieve.Slice trialDivisors layout 96 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_49152 : BitSieve.Slice trialDivisors layout 96 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_65536 : BitSieve.Slice trialDivisors layout 96 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_81920 : BitSieve.Slice trialDivisors layout 96 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_98304 : BitSieve.Slice trialDivisors layout 96 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_114688 : BitSieve.Slice trialDivisors layout 96 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_131072 : BitSieve.Slice trialDivisors layout 96 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_147456 : BitSieve.Slice trialDivisors layout 96 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_163840 : BitSieve.Slice trialDivisors layout 96 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_180224 : BitSieve.Slice trialDivisors layout 96 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_196608 : BitSieve.Slice trialDivisors layout 96 196608 12153 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask96 : layout.CheckedRange 96 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 208761) (by decide +kernel) (((slice96_0.append (slice96_16384.append slice96_32768)).append (slice96_49152.append (slice96_65536.append slice96_81920))).append ((slice96_98304.append (slice96_114688.append slice96_131072)).append ((slice96_147456.append slice96_163840).append (slice96_180224.append slice96_196608))))

private theorem slice97_0 : BitSieve.Slice trialDivisors layout 97 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_16384 : BitSieve.Slice trialDivisors layout 97 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_32768 : BitSieve.Slice trialDivisors layout 97 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_49152 : BitSieve.Slice trialDivisors layout 97 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_65536 : BitSieve.Slice trialDivisors layout 97 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_81920 : BitSieve.Slice trialDivisors layout 97 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_98304 : BitSieve.Slice trialDivisors layout 97 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_114688 : BitSieve.Slice trialDivisors layout 97 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_131072 : BitSieve.Slice trialDivisors layout 97 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_147456 : BitSieve.Slice trialDivisors layout 97 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_163840 : BitSieve.Slice trialDivisors layout 97 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_180224 : BitSieve.Slice trialDivisors layout 97 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_196608 : BitSieve.Slice trialDivisors layout 97 196608 12361 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask97 : layout.CheckedRange 97 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 208969) (by decide +kernel) (((slice97_0.append (slice97_16384.append slice97_32768)).append (slice97_49152.append (slice97_65536.append slice97_81920))).append ((slice97_98304.append (slice97_114688.append slice97_131072)).append ((slice97_147456.append slice97_163840).append (slice97_180224.append slice97_196608))))

private theorem slice98_0 : BitSieve.Slice trialDivisors layout 98 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_16384 : BitSieve.Slice trialDivisors layout 98 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_32768 : BitSieve.Slice trialDivisors layout 98 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_49152 : BitSieve.Slice trialDivisors layout 98 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_65536 : BitSieve.Slice trialDivisors layout 98 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_81920 : BitSieve.Slice trialDivisors layout 98 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_98304 : BitSieve.Slice trialDivisors layout 98 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_114688 : BitSieve.Slice trialDivisors layout 98 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_131072 : BitSieve.Slice trialDivisors layout 98 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_147456 : BitSieve.Slice trialDivisors layout 98 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_163840 : BitSieve.Slice trialDivisors layout 98 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_180224 : BitSieve.Slice trialDivisors layout 98 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_196608 : BitSieve.Slice trialDivisors layout 98 196608 12571 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask98 : layout.CheckedRange 98 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 209179) (by decide +kernel) (((slice98_0.append (slice98_16384.append slice98_32768)).append (slice98_49152.append (slice98_65536.append slice98_81920))).append ((slice98_98304.append (slice98_114688.append slice98_131072)).append ((slice98_147456.append slice98_163840).append (slice98_180224.append slice98_196608))))

private theorem slice99_0 : BitSieve.Slice trialDivisors layout 99 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_16384 : BitSieve.Slice trialDivisors layout 99 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_32768 : BitSieve.Slice trialDivisors layout 99 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_49152 : BitSieve.Slice trialDivisors layout 99 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_65536 : BitSieve.Slice trialDivisors layout 99 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_81920 : BitSieve.Slice trialDivisors layout 99 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_98304 : BitSieve.Slice trialDivisors layout 99 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_114688 : BitSieve.Slice trialDivisors layout 99 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_131072 : BitSieve.Slice trialDivisors layout 99 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_147456 : BitSieve.Slice trialDivisors layout 99 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_163840 : BitSieve.Slice trialDivisors layout 99 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_180224 : BitSieve.Slice trialDivisors layout 99 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_196608 : BitSieve.Slice trialDivisors layout 99 196608 12779 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask99 : layout.CheckedRange 99 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 209387) (by decide +kernel) (((slice99_0.append (slice99_16384.append slice99_32768)).append (slice99_49152.append (slice99_65536.append slice99_81920))).append ((slice99_98304.append (slice99_114688.append slice99_131072)).append ((slice99_147456.append slice99_163840).append (slice99_180224.append slice99_196608))))

private theorem slice100_0 : BitSieve.Slice trialDivisors layout 100 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_16384 : BitSieve.Slice trialDivisors layout 100 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_32768 : BitSieve.Slice trialDivisors layout 100 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_49152 : BitSieve.Slice trialDivisors layout 100 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_65536 : BitSieve.Slice trialDivisors layout 100 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_81920 : BitSieve.Slice trialDivisors layout 100 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_98304 : BitSieve.Slice trialDivisors layout 100 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_114688 : BitSieve.Slice trialDivisors layout 100 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_131072 : BitSieve.Slice trialDivisors layout 100 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_147456 : BitSieve.Slice trialDivisors layout 100 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_163840 : BitSieve.Slice trialDivisors layout 100 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_180224 : BitSieve.Slice trialDivisors layout 100 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_196608 : BitSieve.Slice trialDivisors layout 100 196608 12989 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask100 : layout.CheckedRange 100 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 209597) (by decide +kernel) (((slice100_0.append (slice100_16384.append slice100_32768)).append (slice100_49152.append (slice100_65536.append slice100_81920))).append ((slice100_98304.append (slice100_114688.append slice100_131072)).append ((slice100_147456.append slice100_163840).append (slice100_180224.append slice100_196608))))

private theorem slice101_0 : BitSieve.Slice trialDivisors layout 101 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_16384 : BitSieve.Slice trialDivisors layout 101 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_32768 : BitSieve.Slice trialDivisors layout 101 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_49152 : BitSieve.Slice trialDivisors layout 101 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_65536 : BitSieve.Slice trialDivisors layout 101 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_81920 : BitSieve.Slice trialDivisors layout 101 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_98304 : BitSieve.Slice trialDivisors layout 101 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_114688 : BitSieve.Slice trialDivisors layout 101 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_131072 : BitSieve.Slice trialDivisors layout 101 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_147456 : BitSieve.Slice trialDivisors layout 101 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_163840 : BitSieve.Slice trialDivisors layout 101 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_180224 : BitSieve.Slice trialDivisors layout 101 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_196608 : BitSieve.Slice trialDivisors layout 101 196608 13199 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask101 : layout.CheckedRange 101 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 209807) (by decide +kernel) (((slice101_0.append (slice101_16384.append slice101_32768)).append (slice101_49152.append (slice101_65536.append slice101_81920))).append ((slice101_98304.append (slice101_114688.append slice101_131072)).append ((slice101_147456.append slice101_163840).append (slice101_180224.append slice101_196608))))

private theorem slice102_0 : BitSieve.Slice trialDivisors layout 102 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_16384 : BitSieve.Slice trialDivisors layout 102 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_32768 : BitSieve.Slice trialDivisors layout 102 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_49152 : BitSieve.Slice trialDivisors layout 102 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_65536 : BitSieve.Slice trialDivisors layout 102 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_81920 : BitSieve.Slice trialDivisors layout 102 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_98304 : BitSieve.Slice trialDivisors layout 102 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_114688 : BitSieve.Slice trialDivisors layout 102 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_131072 : BitSieve.Slice trialDivisors layout 102 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_147456 : BitSieve.Slice trialDivisors layout 102 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_163840 : BitSieve.Slice trialDivisors layout 102 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_180224 : BitSieve.Slice trialDivisors layout 102 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_196608 : BitSieve.Slice trialDivisors layout 102 196608 13408 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask102 : layout.CheckedRange 102 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 210016) (by decide +kernel) (((slice102_0.append (slice102_16384.append slice102_32768)).append (slice102_49152.append (slice102_65536.append slice102_81920))).append ((slice102_98304.append (slice102_114688.append slice102_131072)).append ((slice102_147456.append slice102_163840).append (slice102_180224.append slice102_196608))))

private theorem slice103_0 : BitSieve.Slice trialDivisors layout 103 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_16384 : BitSieve.Slice trialDivisors layout 103 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_32768 : BitSieve.Slice trialDivisors layout 103 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_49152 : BitSieve.Slice trialDivisors layout 103 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_65536 : BitSieve.Slice trialDivisors layout 103 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_81920 : BitSieve.Slice trialDivisors layout 103 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_98304 : BitSieve.Slice trialDivisors layout 103 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_114688 : BitSieve.Slice trialDivisors layout 103 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_131072 : BitSieve.Slice trialDivisors layout 103 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_147456 : BitSieve.Slice trialDivisors layout 103 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_163840 : BitSieve.Slice trialDivisors layout 103 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_180224 : BitSieve.Slice trialDivisors layout 103 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_196608 : BitSieve.Slice trialDivisors layout 103 196608 13619 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask103 : layout.CheckedRange 103 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 210227) (by decide +kernel) (((slice103_0.append (slice103_16384.append slice103_32768)).append (slice103_49152.append (slice103_65536.append slice103_81920))).append ((slice103_98304.append (slice103_114688.append slice103_131072)).append ((slice103_147456.append slice103_163840).append (slice103_180224.append slice103_196608))))

theorem windowRange96 : layout.CheckedRange 96 8 :=
  (((mask96.append mask97).append (mask98.append mask99)).append ((mask100.append mask101).append (mask102.append mask103)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart24
