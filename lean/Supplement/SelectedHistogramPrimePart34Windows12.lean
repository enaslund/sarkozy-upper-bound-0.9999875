module

public import Supplement.SelectedHistogramPrimePart34Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart34

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice96_0 : BitSieve.Slice trialDivisors layout 96 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_262144 : BitSieve.Slice trialDivisors layout 96 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_524288 : BitSieve.Slice trialDivisors layout 96 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_786432 : BitSieve.Slice trialDivisors layout 96 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_1048576 : BitSieve.Slice trialDivisors layout 96 1048576 132667 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask96 : layout.CheckedRange 96 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1181243) (by decide +kernel) ((slice96_0.append slice96_262144).append (slice96_524288.append (slice96_786432.append slice96_1048576)))

private theorem slice97_0 : BitSieve.Slice trialDivisors layout 97 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_262144 : BitSieve.Slice trialDivisors layout 97 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_524288 : BitSieve.Slice trialDivisors layout 97 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_786432 : BitSieve.Slice trialDivisors layout 97 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_1048576 : BitSieve.Slice trialDivisors layout 97 1048576 133849 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask97 : layout.CheckedRange 97 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1182425) (by decide +kernel) ((slice97_0.append slice97_262144).append (slice97_524288.append (slice97_786432.append slice97_1048576)))

private theorem slice98_0 : BitSieve.Slice trialDivisors layout 98 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_262144 : BitSieve.Slice trialDivisors layout 98 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_524288 : BitSieve.Slice trialDivisors layout 98 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_786432 : BitSieve.Slice trialDivisors layout 98 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_1048576 : BitSieve.Slice trialDivisors layout 98 1048576 135031 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask98 : layout.CheckedRange 98 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1183607) (by decide +kernel) ((slice98_0.append slice98_262144).append (slice98_524288.append (slice98_786432.append slice98_1048576)))

private theorem slice99_0 : BitSieve.Slice trialDivisors layout 99 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_262144 : BitSieve.Slice trialDivisors layout 99 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_524288 : BitSieve.Slice trialDivisors layout 99 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_786432 : BitSieve.Slice trialDivisors layout 99 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_1048576 : BitSieve.Slice trialDivisors layout 99 1048576 136214 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask99 : layout.CheckedRange 99 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1184790) (by decide +kernel) ((slice99_0.append slice99_262144).append (slice99_524288.append (slice99_786432.append slice99_1048576)))

private theorem slice100_0 : BitSieve.Slice trialDivisors layout 100 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_262144 : BitSieve.Slice trialDivisors layout 100 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_524288 : BitSieve.Slice trialDivisors layout 100 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_786432 : BitSieve.Slice trialDivisors layout 100 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_1048576 : BitSieve.Slice trialDivisors layout 100 1048576 137400 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask100 : layout.CheckedRange 100 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1185976) (by decide +kernel) ((slice100_0.append slice100_262144).append (slice100_524288.append (slice100_786432.append slice100_1048576)))

private theorem slice101_0 : BitSieve.Slice trialDivisors layout 101 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_262144 : BitSieve.Slice trialDivisors layout 101 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_524288 : BitSieve.Slice trialDivisors layout 101 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_786432 : BitSieve.Slice trialDivisors layout 101 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_1048576 : BitSieve.Slice trialDivisors layout 101 1048576 138585 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask101 : layout.CheckedRange 101 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1187161) (by decide +kernel) ((slice101_0.append slice101_262144).append (slice101_524288.append (slice101_786432.append slice101_1048576)))

private theorem slice102_0 : BitSieve.Slice trialDivisors layout 102 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_262144 : BitSieve.Slice trialDivisors layout 102 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_524288 : BitSieve.Slice trialDivisors layout 102 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_786432 : BitSieve.Slice trialDivisors layout 102 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_1048576 : BitSieve.Slice trialDivisors layout 102 1048576 139773 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask102 : layout.CheckedRange 102 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1188349) (by decide +kernel) ((slice102_0.append slice102_262144).append (slice102_524288.append (slice102_786432.append slice102_1048576)))

private theorem slice103_0 : BitSieve.Slice trialDivisors layout 103 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_262144 : BitSieve.Slice trialDivisors layout 103 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_524288 : BitSieve.Slice trialDivisors layout 103 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_786432 : BitSieve.Slice trialDivisors layout 103 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_1048576 : BitSieve.Slice trialDivisors layout 103 1048576 140961 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask103 : layout.CheckedRange 103 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1189537) (by decide +kernel) ((slice103_0.append slice103_262144).append (slice103_524288.append (slice103_786432.append slice103_1048576)))

theorem windowRange96 : layout.CheckedRange 96 8 :=
  (((mask96.append mask97).append (mask98.append mask99)).append ((mask100.append mask101).append (mask102.append mask103)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart34
