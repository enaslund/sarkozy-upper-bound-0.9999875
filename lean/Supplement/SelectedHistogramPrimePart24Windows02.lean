module

public import Supplement.SelectedHistogramPrimePart24Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart24

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice16_0 : BitSieve.Slice trialDivisors layout 16 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_16384 : BitSieve.Slice trialDivisors layout 16 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_32768 : BitSieve.Slice trialDivisors layout 16 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_49152 : BitSieve.Slice trialDivisors layout 16 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_65536 : BitSieve.Slice trialDivisors layout 16 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_81920 : BitSieve.Slice trialDivisors layout 16 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_98304 : BitSieve.Slice trialDivisors layout 16 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_114688 : BitSieve.Slice trialDivisors layout 16 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_131072 : BitSieve.Slice trialDivisors layout 16 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_147456 : BitSieve.Slice trialDivisors layout 16 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_163840 : BitSieve.Slice trialDivisors layout 16 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_180224 : BitSieve.Slice trialDivisors layout 16 180224 12494 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask16 : layout.CheckedRange 16 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 192718) (by decide +kernel) (((slice16_0.append (slice16_16384.append slice16_32768)).append (slice16_49152.append (slice16_65536.append slice16_81920))).append ((slice16_98304.append (slice16_114688.append slice16_131072)).append (slice16_147456.append (slice16_163840.append slice16_180224))))

private theorem slice17_0 : BitSieve.Slice trialDivisors layout 17 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_16384 : BitSieve.Slice trialDivisors layout 17 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_32768 : BitSieve.Slice trialDivisors layout 17 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_49152 : BitSieve.Slice trialDivisors layout 17 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_65536 : BitSieve.Slice trialDivisors layout 17 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_81920 : BitSieve.Slice trialDivisors layout 17 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_98304 : BitSieve.Slice trialDivisors layout 17 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_114688 : BitSieve.Slice trialDivisors layout 17 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_131072 : BitSieve.Slice trialDivisors layout 17 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_147456 : BitSieve.Slice trialDivisors layout 17 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_163840 : BitSieve.Slice trialDivisors layout 17 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_180224 : BitSieve.Slice trialDivisors layout 17 180224 12687 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask17 : layout.CheckedRange 17 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 192911) (by decide +kernel) (((slice17_0.append (slice17_16384.append slice17_32768)).append (slice17_49152.append (slice17_65536.append slice17_81920))).append ((slice17_98304.append (slice17_114688.append slice17_131072)).append (slice17_147456.append (slice17_163840.append slice17_180224))))

private theorem slice18_0 : BitSieve.Slice trialDivisors layout 18 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_16384 : BitSieve.Slice trialDivisors layout 18 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_32768 : BitSieve.Slice trialDivisors layout 18 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_49152 : BitSieve.Slice trialDivisors layout 18 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_65536 : BitSieve.Slice trialDivisors layout 18 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_81920 : BitSieve.Slice trialDivisors layout 18 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_98304 : BitSieve.Slice trialDivisors layout 18 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_114688 : BitSieve.Slice trialDivisors layout 18 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_131072 : BitSieve.Slice trialDivisors layout 18 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_147456 : BitSieve.Slice trialDivisors layout 18 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_163840 : BitSieve.Slice trialDivisors layout 18 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_180224 : BitSieve.Slice trialDivisors layout 18 180224 12880 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask18 : layout.CheckedRange 18 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 193104) (by decide +kernel) (((slice18_0.append (slice18_16384.append slice18_32768)).append (slice18_49152.append (slice18_65536.append slice18_81920))).append ((slice18_98304.append (slice18_114688.append slice18_131072)).append (slice18_147456.append (slice18_163840.append slice18_180224))))

private theorem slice19_0 : BitSieve.Slice trialDivisors layout 19 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_16384 : BitSieve.Slice trialDivisors layout 19 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_32768 : BitSieve.Slice trialDivisors layout 19 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_49152 : BitSieve.Slice trialDivisors layout 19 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_65536 : BitSieve.Slice trialDivisors layout 19 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_81920 : BitSieve.Slice trialDivisors layout 19 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_98304 : BitSieve.Slice trialDivisors layout 19 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_114688 : BitSieve.Slice trialDivisors layout 19 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_131072 : BitSieve.Slice trialDivisors layout 19 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_147456 : BitSieve.Slice trialDivisors layout 19 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_163840 : BitSieve.Slice trialDivisors layout 19 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_180224 : BitSieve.Slice trialDivisors layout 19 180224 13073 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask19 : layout.CheckedRange 19 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 193297) (by decide +kernel) (((slice19_0.append (slice19_16384.append slice19_32768)).append (slice19_49152.append (slice19_65536.append slice19_81920))).append ((slice19_98304.append (slice19_114688.append slice19_131072)).append (slice19_147456.append (slice19_163840.append slice19_180224))))

private theorem slice20_0 : BitSieve.Slice trialDivisors layout 20 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_16384 : BitSieve.Slice trialDivisors layout 20 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_32768 : BitSieve.Slice trialDivisors layout 20 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_49152 : BitSieve.Slice trialDivisors layout 20 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_65536 : BitSieve.Slice trialDivisors layout 20 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_81920 : BitSieve.Slice trialDivisors layout 20 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_98304 : BitSieve.Slice trialDivisors layout 20 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_114688 : BitSieve.Slice trialDivisors layout 20 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_131072 : BitSieve.Slice trialDivisors layout 20 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_147456 : BitSieve.Slice trialDivisors layout 20 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_163840 : BitSieve.Slice trialDivisors layout 20 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_180224 : BitSieve.Slice trialDivisors layout 20 180224 13266 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask20 : layout.CheckedRange 20 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 193490) (by decide +kernel) (((slice20_0.append (slice20_16384.append slice20_32768)).append (slice20_49152.append (slice20_65536.append slice20_81920))).append ((slice20_98304.append (slice20_114688.append slice20_131072)).append (slice20_147456.append (slice20_163840.append slice20_180224))))

private theorem slice21_0 : BitSieve.Slice trialDivisors layout 21 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_16384 : BitSieve.Slice trialDivisors layout 21 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_32768 : BitSieve.Slice trialDivisors layout 21 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_49152 : BitSieve.Slice trialDivisors layout 21 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_65536 : BitSieve.Slice trialDivisors layout 21 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_81920 : BitSieve.Slice trialDivisors layout 21 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_98304 : BitSieve.Slice trialDivisors layout 21 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_114688 : BitSieve.Slice trialDivisors layout 21 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_131072 : BitSieve.Slice trialDivisors layout 21 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_147456 : BitSieve.Slice trialDivisors layout 21 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_163840 : BitSieve.Slice trialDivisors layout 21 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_180224 : BitSieve.Slice trialDivisors layout 21 180224 13460 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask21 : layout.CheckedRange 21 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 193684) (by decide +kernel) (((slice21_0.append (slice21_16384.append slice21_32768)).append (slice21_49152.append (slice21_65536.append slice21_81920))).append ((slice21_98304.append (slice21_114688.append slice21_131072)).append (slice21_147456.append (slice21_163840.append slice21_180224))))

private theorem slice22_0 : BitSieve.Slice trialDivisors layout 22 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_16384 : BitSieve.Slice trialDivisors layout 22 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_32768 : BitSieve.Slice trialDivisors layout 22 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_49152 : BitSieve.Slice trialDivisors layout 22 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_65536 : BitSieve.Slice trialDivisors layout 22 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_81920 : BitSieve.Slice trialDivisors layout 22 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_98304 : BitSieve.Slice trialDivisors layout 22 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_114688 : BitSieve.Slice trialDivisors layout 22 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_131072 : BitSieve.Slice trialDivisors layout 22 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_147456 : BitSieve.Slice trialDivisors layout 22 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_163840 : BitSieve.Slice trialDivisors layout 22 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_180224 : BitSieve.Slice trialDivisors layout 22 180224 13654 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask22 : layout.CheckedRange 22 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 193878) (by decide +kernel) (((slice22_0.append (slice22_16384.append slice22_32768)).append (slice22_49152.append (slice22_65536.append slice22_81920))).append ((slice22_98304.append (slice22_114688.append slice22_131072)).append (slice22_147456.append (slice22_163840.append slice22_180224))))

private theorem slice23_0 : BitSieve.Slice trialDivisors layout 23 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_16384 : BitSieve.Slice trialDivisors layout 23 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_32768 : BitSieve.Slice trialDivisors layout 23 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_49152 : BitSieve.Slice trialDivisors layout 23 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_65536 : BitSieve.Slice trialDivisors layout 23 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_81920 : BitSieve.Slice trialDivisors layout 23 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_98304 : BitSieve.Slice trialDivisors layout 23 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_114688 : BitSieve.Slice trialDivisors layout 23 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_131072 : BitSieve.Slice trialDivisors layout 23 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_147456 : BitSieve.Slice trialDivisors layout 23 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_163840 : BitSieve.Slice trialDivisors layout 23 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_180224 : BitSieve.Slice trialDivisors layout 23 180224 13847 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask23 : layout.CheckedRange 23 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 194071) (by decide +kernel) (((slice23_0.append (slice23_16384.append slice23_32768)).append (slice23_49152.append (slice23_65536.append slice23_81920))).append ((slice23_98304.append (slice23_114688.append slice23_131072)).append (slice23_147456.append (slice23_163840.append slice23_180224))))

theorem windowRange16 : layout.CheckedRange 16 8 :=
  (((mask16.append mask17).append (mask18.append mask19)).append ((mask20.append mask21).append (mask22.append mask23)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart24
