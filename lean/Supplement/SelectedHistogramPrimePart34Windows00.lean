module

public import Supplement.SelectedHistogramPrimePart34Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart34

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice0_0 : BitSieve.Slice trialDivisors layout 0 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice0_262144 : BitSieve.Slice trialDivisors layout 0 262144 237452 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask0 : layout.CheckedRange 0 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 499596) (by decide +kernel) (slice0_0.append slice0_262144)

private theorem slice1_0 : BitSieve.Slice trialDivisors layout 1 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_262144 : BitSieve.Slice trialDivisors layout 1 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_524288 : BitSieve.Slice trialDivisors layout 1 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_786432 : BitSieve.Slice trialDivisors layout 1 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_1048576 : BitSieve.Slice trialDivisors layout 1 1048576 25666 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask1 : layout.CheckedRange 1 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1074242) (by decide +kernel) ((slice1_0.append slice1_262144).append (slice1_524288.append (slice1_786432.append slice1_1048576)))

private theorem slice2_0 : BitSieve.Slice trialDivisors layout 2 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_262144 : BitSieve.Slice trialDivisors layout 2 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_524288 : BitSieve.Slice trialDivisors layout 2 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_786432 : BitSieve.Slice trialDivisors layout 2 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_1048576 : BitSieve.Slice trialDivisors layout 2 1048576 26740 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask2 : layout.CheckedRange 2 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1075316) (by decide +kernel) ((slice2_0.append slice2_262144).append (slice2_524288.append (slice2_786432.append slice2_1048576)))

private theorem slice3_0 : BitSieve.Slice trialDivisors layout 3 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_262144 : BitSieve.Slice trialDivisors layout 3 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_524288 : BitSieve.Slice trialDivisors layout 3 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_786432 : BitSieve.Slice trialDivisors layout 3 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_1048576 : BitSieve.Slice trialDivisors layout 3 1048576 27815 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask3 : layout.CheckedRange 3 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1076391) (by decide +kernel) ((slice3_0.append slice3_262144).append (slice3_524288.append (slice3_786432.append slice3_1048576)))

private theorem slice4_0 : BitSieve.Slice trialDivisors layout 4 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_262144 : BitSieve.Slice trialDivisors layout 4 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_524288 : BitSieve.Slice trialDivisors layout 4 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_786432 : BitSieve.Slice trialDivisors layout 4 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_1048576 : BitSieve.Slice trialDivisors layout 4 1048576 28891 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask4 : layout.CheckedRange 4 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1077467) (by decide +kernel) ((slice4_0.append slice4_262144).append (slice4_524288.append (slice4_786432.append slice4_1048576)))

private theorem slice5_0 : BitSieve.Slice trialDivisors layout 5 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_262144 : BitSieve.Slice trialDivisors layout 5 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_524288 : BitSieve.Slice trialDivisors layout 5 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_786432 : BitSieve.Slice trialDivisors layout 5 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_1048576 : BitSieve.Slice trialDivisors layout 5 1048576 29969 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask5 : layout.CheckedRange 5 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1078545) (by decide +kernel) ((slice5_0.append slice5_262144).append (slice5_524288.append (slice5_786432.append slice5_1048576)))

private theorem slice6_0 : BitSieve.Slice trialDivisors layout 6 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_262144 : BitSieve.Slice trialDivisors layout 6 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_524288 : BitSieve.Slice trialDivisors layout 6 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_786432 : BitSieve.Slice trialDivisors layout 6 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_1048576 : BitSieve.Slice trialDivisors layout 6 1048576 31048 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask6 : layout.CheckedRange 6 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1079624) (by decide +kernel) ((slice6_0.append slice6_262144).append (slice6_524288.append (slice6_786432.append slice6_1048576)))

private theorem slice7_0 : BitSieve.Slice trialDivisors layout 7 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_262144 : BitSieve.Slice trialDivisors layout 7 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_524288 : BitSieve.Slice trialDivisors layout 7 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_786432 : BitSieve.Slice trialDivisors layout 7 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_1048576 : BitSieve.Slice trialDivisors layout 7 1048576 32127 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask7 : layout.CheckedRange 7 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1080703) (by decide +kernel) ((slice7_0.append slice7_262144).append (slice7_524288.append (slice7_786432.append slice7_1048576)))

theorem windowRange0 : layout.CheckedRange 0 8 :=
  (((mask0.append mask1).append (mask2.append mask3)).append ((mask4.append mask5).append (mask6.append mask7)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart34
