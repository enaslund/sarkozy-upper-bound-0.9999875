module

public import Supplement.SelectedHistogramPrimePart22Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart22

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice56_0 : BitSieve.Slice trialDivisors layout 56 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_16384 : BitSieve.Slice trialDivisors layout 56 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_32768 : BitSieve.Slice trialDivisors layout 56 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_49152 : BitSieve.Slice trialDivisors layout 56 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_65536 : BitSieve.Slice trialDivisors layout 56 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_81920 : BitSieve.Slice trialDivisors layout 56 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_98304 : BitSieve.Slice trialDivisors layout 56 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_114688 : BitSieve.Slice trialDivisors layout 56 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_131072 : BitSieve.Slice trialDivisors layout 56 131072 10865 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask56 : layout.CheckedRange 56 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 141937) (by decide +kernel) (((slice56_0.append slice56_16384).append (slice56_32768.append slice56_49152)).append ((slice56_65536.append slice56_81920).append (slice56_98304.append (slice56_114688.append slice56_131072))))

private theorem slice57_0 : BitSieve.Slice trialDivisors layout 57 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_16384 : BitSieve.Slice trialDivisors layout 57 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_32768 : BitSieve.Slice trialDivisors layout 57 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_49152 : BitSieve.Slice trialDivisors layout 57 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_65536 : BitSieve.Slice trialDivisors layout 57 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_81920 : BitSieve.Slice trialDivisors layout 57 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_98304 : BitSieve.Slice trialDivisors layout 57 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_114688 : BitSieve.Slice trialDivisors layout 57 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_131072 : BitSieve.Slice trialDivisors layout 57 131072 11007 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask57 : layout.CheckedRange 57 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 142079) (by decide +kernel) (((slice57_0.append slice57_16384).append (slice57_32768.append slice57_49152)).append ((slice57_65536.append slice57_81920).append (slice57_98304.append (slice57_114688.append slice57_131072))))

private theorem slice58_0 : BitSieve.Slice trialDivisors layout 58 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_16384 : BitSieve.Slice trialDivisors layout 58 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_32768 : BitSieve.Slice trialDivisors layout 58 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_49152 : BitSieve.Slice trialDivisors layout 58 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_65536 : BitSieve.Slice trialDivisors layout 58 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_81920 : BitSieve.Slice trialDivisors layout 58 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_98304 : BitSieve.Slice trialDivisors layout 58 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_114688 : BitSieve.Slice trialDivisors layout 58 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_131072 : BitSieve.Slice trialDivisors layout 58 131072 11149 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask58 : layout.CheckedRange 58 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 142221) (by decide +kernel) (((slice58_0.append slice58_16384).append (slice58_32768.append slice58_49152)).append ((slice58_65536.append slice58_81920).append (slice58_98304.append (slice58_114688.append slice58_131072))))

private theorem slice59_0 : BitSieve.Slice trialDivisors layout 59 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_16384 : BitSieve.Slice trialDivisors layout 59 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_32768 : BitSieve.Slice trialDivisors layout 59 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_49152 : BitSieve.Slice trialDivisors layout 59 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_65536 : BitSieve.Slice trialDivisors layout 59 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_81920 : BitSieve.Slice trialDivisors layout 59 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_98304 : BitSieve.Slice trialDivisors layout 59 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_114688 : BitSieve.Slice trialDivisors layout 59 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_131072 : BitSieve.Slice trialDivisors layout 59 131072 11291 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask59 : layout.CheckedRange 59 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 142363) (by decide +kernel) (((slice59_0.append slice59_16384).append (slice59_32768.append slice59_49152)).append ((slice59_65536.append slice59_81920).append (slice59_98304.append (slice59_114688.append slice59_131072))))

private theorem slice60_0 : BitSieve.Slice trialDivisors layout 60 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_16384 : BitSieve.Slice trialDivisors layout 60 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_32768 : BitSieve.Slice trialDivisors layout 60 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_49152 : BitSieve.Slice trialDivisors layout 60 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_65536 : BitSieve.Slice trialDivisors layout 60 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_81920 : BitSieve.Slice trialDivisors layout 60 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_98304 : BitSieve.Slice trialDivisors layout 60 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_114688 : BitSieve.Slice trialDivisors layout 60 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_131072 : BitSieve.Slice trialDivisors layout 60 131072 11433 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask60 : layout.CheckedRange 60 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 142505) (by decide +kernel) (((slice60_0.append slice60_16384).append (slice60_32768.append slice60_49152)).append ((slice60_65536.append slice60_81920).append (slice60_98304.append (slice60_114688.append slice60_131072))))

private theorem slice61_0 : BitSieve.Slice trialDivisors layout 61 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_16384 : BitSieve.Slice trialDivisors layout 61 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_32768 : BitSieve.Slice trialDivisors layout 61 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_49152 : BitSieve.Slice trialDivisors layout 61 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_65536 : BitSieve.Slice trialDivisors layout 61 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_81920 : BitSieve.Slice trialDivisors layout 61 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_98304 : BitSieve.Slice trialDivisors layout 61 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_114688 : BitSieve.Slice trialDivisors layout 61 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_131072 : BitSieve.Slice trialDivisors layout 61 131072 11576 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask61 : layout.CheckedRange 61 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 142648) (by decide +kernel) (((slice61_0.append slice61_16384).append (slice61_32768.append slice61_49152)).append ((slice61_65536.append slice61_81920).append (slice61_98304.append (slice61_114688.append slice61_131072))))

private theorem slice62_0 : BitSieve.Slice trialDivisors layout 62 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_16384 : BitSieve.Slice trialDivisors layout 62 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_32768 : BitSieve.Slice trialDivisors layout 62 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_49152 : BitSieve.Slice trialDivisors layout 62 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_65536 : BitSieve.Slice trialDivisors layout 62 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_81920 : BitSieve.Slice trialDivisors layout 62 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_98304 : BitSieve.Slice trialDivisors layout 62 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_114688 : BitSieve.Slice trialDivisors layout 62 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_131072 : BitSieve.Slice trialDivisors layout 62 131072 11719 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask62 : layout.CheckedRange 62 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 142791) (by decide +kernel) (((slice62_0.append slice62_16384).append (slice62_32768.append slice62_49152)).append ((slice62_65536.append slice62_81920).append (slice62_98304.append (slice62_114688.append slice62_131072))))

private theorem slice63_0 : BitSieve.Slice trialDivisors layout 63 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_16384 : BitSieve.Slice trialDivisors layout 63 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_32768 : BitSieve.Slice trialDivisors layout 63 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_49152 : BitSieve.Slice trialDivisors layout 63 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_65536 : BitSieve.Slice trialDivisors layout 63 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_81920 : BitSieve.Slice trialDivisors layout 63 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_98304 : BitSieve.Slice trialDivisors layout 63 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_114688 : BitSieve.Slice trialDivisors layout 63 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_131072 : BitSieve.Slice trialDivisors layout 63 131072 11861 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask63 : layout.CheckedRange 63 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 142933) (by decide +kernel) (((slice63_0.append slice63_16384).append (slice63_32768.append slice63_49152)).append ((slice63_65536.append slice63_81920).append (slice63_98304.append (slice63_114688.append slice63_131072))))

theorem windowRange56 : layout.CheckedRange 56 8 :=
  (((mask56.append mask57).append (mask58.append mask59)).append ((mask60.append mask61).append (mask62.append mask63)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart22
