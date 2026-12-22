module

public import Supplement.SelectedHistogramPrimePart24Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart24

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice0_0 : BitSieve.Slice trialDivisors layout 0 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice0_16384 : BitSieve.Slice trialDivisors layout 0 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice0_32768 : BitSieve.Slice trialDivisors layout 0 32768 4904 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask0 : layout.CheckedRange 0 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 37672) (by decide +kernel) (slice0_0.append (slice0_16384.append slice0_32768))

private theorem slice1_0 : BitSieve.Slice trialDivisors layout 1 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_16384 : BitSieve.Slice trialDivisors layout 1 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_32768 : BitSieve.Slice trialDivisors layout 1 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_49152 : BitSieve.Slice trialDivisors layout 1 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_65536 : BitSieve.Slice trialDivisors layout 1 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_81920 : BitSieve.Slice trialDivisors layout 1 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_98304 : BitSieve.Slice trialDivisors layout 1 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_114688 : BitSieve.Slice trialDivisors layout 1 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_131072 : BitSieve.Slice trialDivisors layout 1 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_147456 : BitSieve.Slice trialDivisors layout 1 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_163840 : BitSieve.Slice trialDivisors layout 1 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_180224 : BitSieve.Slice trialDivisors layout 1 180224 9626 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask1 : layout.CheckedRange 1 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 189850) (by decide +kernel) (((slice1_0.append (slice1_16384.append slice1_32768)).append (slice1_49152.append (slice1_65536.append slice1_81920))).append ((slice1_98304.append (slice1_114688.append slice1_131072)).append (slice1_147456.append (slice1_163840.append slice1_180224))))

private theorem slice2_0 : BitSieve.Slice trialDivisors layout 2 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_16384 : BitSieve.Slice trialDivisors layout 2 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_32768 : BitSieve.Slice trialDivisors layout 2 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_49152 : BitSieve.Slice trialDivisors layout 2 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_65536 : BitSieve.Slice trialDivisors layout 2 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_81920 : BitSieve.Slice trialDivisors layout 2 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_98304 : BitSieve.Slice trialDivisors layout 2 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_114688 : BitSieve.Slice trialDivisors layout 2 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_131072 : BitSieve.Slice trialDivisors layout 2 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_147456 : BitSieve.Slice trialDivisors layout 2 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_163840 : BitSieve.Slice trialDivisors layout 2 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_180224 : BitSieve.Slice trialDivisors layout 2 180224 9817 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask2 : layout.CheckedRange 2 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 190041) (by decide +kernel) (((slice2_0.append (slice2_16384.append slice2_32768)).append (slice2_49152.append (slice2_65536.append slice2_81920))).append ((slice2_98304.append (slice2_114688.append slice2_131072)).append (slice2_147456.append (slice2_163840.append slice2_180224))))

private theorem slice3_0 : BitSieve.Slice trialDivisors layout 3 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_16384 : BitSieve.Slice trialDivisors layout 3 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_32768 : BitSieve.Slice trialDivisors layout 3 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_49152 : BitSieve.Slice trialDivisors layout 3 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_65536 : BitSieve.Slice trialDivisors layout 3 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_81920 : BitSieve.Slice trialDivisors layout 3 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_98304 : BitSieve.Slice trialDivisors layout 3 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_114688 : BitSieve.Slice trialDivisors layout 3 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_131072 : BitSieve.Slice trialDivisors layout 3 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_147456 : BitSieve.Slice trialDivisors layout 3 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_163840 : BitSieve.Slice trialDivisors layout 3 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_180224 : BitSieve.Slice trialDivisors layout 3 180224 10006 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask3 : layout.CheckedRange 3 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 190230) (by decide +kernel) (((slice3_0.append (slice3_16384.append slice3_32768)).append (slice3_49152.append (slice3_65536.append slice3_81920))).append ((slice3_98304.append (slice3_114688.append slice3_131072)).append (slice3_147456.append (slice3_163840.append slice3_180224))))

private theorem slice4_0 : BitSieve.Slice trialDivisors layout 4 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_16384 : BitSieve.Slice trialDivisors layout 4 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_32768 : BitSieve.Slice trialDivisors layout 4 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_49152 : BitSieve.Slice trialDivisors layout 4 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_65536 : BitSieve.Slice trialDivisors layout 4 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_81920 : BitSieve.Slice trialDivisors layout 4 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_98304 : BitSieve.Slice trialDivisors layout 4 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_114688 : BitSieve.Slice trialDivisors layout 4 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_131072 : BitSieve.Slice trialDivisors layout 4 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_147456 : BitSieve.Slice trialDivisors layout 4 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_163840 : BitSieve.Slice trialDivisors layout 4 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_180224 : BitSieve.Slice trialDivisors layout 4 180224 10197 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask4 : layout.CheckedRange 4 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 190421) (by decide +kernel) (((slice4_0.append (slice4_16384.append slice4_32768)).append (slice4_49152.append (slice4_65536.append slice4_81920))).append ((slice4_98304.append (slice4_114688.append slice4_131072)).append (slice4_147456.append (slice4_163840.append slice4_180224))))

private theorem slice5_0 : BitSieve.Slice trialDivisors layout 5 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_16384 : BitSieve.Slice trialDivisors layout 5 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_32768 : BitSieve.Slice trialDivisors layout 5 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_49152 : BitSieve.Slice trialDivisors layout 5 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_65536 : BitSieve.Slice trialDivisors layout 5 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_81920 : BitSieve.Slice trialDivisors layout 5 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_98304 : BitSieve.Slice trialDivisors layout 5 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_114688 : BitSieve.Slice trialDivisors layout 5 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_131072 : BitSieve.Slice trialDivisors layout 5 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_147456 : BitSieve.Slice trialDivisors layout 5 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_163840 : BitSieve.Slice trialDivisors layout 5 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_180224 : BitSieve.Slice trialDivisors layout 5 180224 10387 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask5 : layout.CheckedRange 5 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 190611) (by decide +kernel) (((slice5_0.append (slice5_16384.append slice5_32768)).append (slice5_49152.append (slice5_65536.append slice5_81920))).append ((slice5_98304.append (slice5_114688.append slice5_131072)).append (slice5_147456.append (slice5_163840.append slice5_180224))))

private theorem slice6_0 : BitSieve.Slice trialDivisors layout 6 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_16384 : BitSieve.Slice trialDivisors layout 6 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_32768 : BitSieve.Slice trialDivisors layout 6 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_49152 : BitSieve.Slice trialDivisors layout 6 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_65536 : BitSieve.Slice trialDivisors layout 6 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_81920 : BitSieve.Slice trialDivisors layout 6 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_98304 : BitSieve.Slice trialDivisors layout 6 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_114688 : BitSieve.Slice trialDivisors layout 6 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_131072 : BitSieve.Slice trialDivisors layout 6 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_147456 : BitSieve.Slice trialDivisors layout 6 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_163840 : BitSieve.Slice trialDivisors layout 6 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_180224 : BitSieve.Slice trialDivisors layout 6 180224 10577 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask6 : layout.CheckedRange 6 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 190801) (by decide +kernel) (((slice6_0.append (slice6_16384.append slice6_32768)).append (slice6_49152.append (slice6_65536.append slice6_81920))).append ((slice6_98304.append (slice6_114688.append slice6_131072)).append (slice6_147456.append (slice6_163840.append slice6_180224))))

private theorem slice7_0 : BitSieve.Slice trialDivisors layout 7 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_16384 : BitSieve.Slice trialDivisors layout 7 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_32768 : BitSieve.Slice trialDivisors layout 7 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_49152 : BitSieve.Slice trialDivisors layout 7 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_65536 : BitSieve.Slice trialDivisors layout 7 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_81920 : BitSieve.Slice trialDivisors layout 7 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_98304 : BitSieve.Slice trialDivisors layout 7 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_114688 : BitSieve.Slice trialDivisors layout 7 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_131072 : BitSieve.Slice trialDivisors layout 7 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_147456 : BitSieve.Slice trialDivisors layout 7 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_163840 : BitSieve.Slice trialDivisors layout 7 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_180224 : BitSieve.Slice trialDivisors layout 7 180224 10769 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask7 : layout.CheckedRange 7 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 190993) (by decide +kernel) (((slice7_0.append (slice7_16384.append slice7_32768)).append (slice7_49152.append (slice7_65536.append slice7_81920))).append ((slice7_98304.append (slice7_114688.append slice7_131072)).append (slice7_147456.append (slice7_163840.append slice7_180224))))

theorem windowRange0 : layout.CheckedRange 0 8 :=
  (((mask0.append mask1).append (mask2.append mask3)).append ((mask4.append mask5).append (mask6.append mask7)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart24
