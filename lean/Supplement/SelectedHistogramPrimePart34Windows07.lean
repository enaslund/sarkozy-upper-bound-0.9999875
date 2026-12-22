module

public import Supplement.SelectedHistogramPrimePart34Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart34

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice56_0 : BitSieve.Slice trialDivisors layout 56 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_262144 : BitSieve.Slice trialDivisors layout 56 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_524288 : BitSieve.Slice trialDivisors layout 56 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_786432 : BitSieve.Slice trialDivisors layout 56 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_1048576 : BitSieve.Slice trialDivisors layout 56 1048576 86373 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask56 : layout.CheckedRange 56 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1134949) (by decide +kernel) ((slice56_0.append slice56_262144).append (slice56_524288.append (slice56_786432.append slice56_1048576)))

private theorem slice57_0 : BitSieve.Slice trialDivisors layout 57 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_262144 : BitSieve.Slice trialDivisors layout 57 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_524288 : BitSieve.Slice trialDivisors layout 57 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_786432 : BitSieve.Slice trialDivisors layout 57 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_1048576 : BitSieve.Slice trialDivisors layout 57 1048576 87507 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask57 : layout.CheckedRange 57 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1136083) (by decide +kernel) ((slice57_0.append slice57_262144).append (slice57_524288.append (slice57_786432.append slice57_1048576)))

private theorem slice58_0 : BitSieve.Slice trialDivisors layout 58 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_262144 : BitSieve.Slice trialDivisors layout 58 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_524288 : BitSieve.Slice trialDivisors layout 58 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_786432 : BitSieve.Slice trialDivisors layout 58 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_1048576 : BitSieve.Slice trialDivisors layout 58 1048576 88644 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask58 : layout.CheckedRange 58 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1137220) (by decide +kernel) ((slice58_0.append slice58_262144).append (slice58_524288.append (slice58_786432.append slice58_1048576)))

private theorem slice59_0 : BitSieve.Slice trialDivisors layout 59 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_262144 : BitSieve.Slice trialDivisors layout 59 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_524288 : BitSieve.Slice trialDivisors layout 59 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_786432 : BitSieve.Slice trialDivisors layout 59 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_1048576 : BitSieve.Slice trialDivisors layout 59 1048576 89781 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask59 : layout.CheckedRange 59 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1138357) (by decide +kernel) ((slice59_0.append slice59_262144).append (slice59_524288.append (slice59_786432.append slice59_1048576)))

private theorem slice60_0 : BitSieve.Slice trialDivisors layout 60 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_262144 : BitSieve.Slice trialDivisors layout 60 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_524288 : BitSieve.Slice trialDivisors layout 60 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_786432 : BitSieve.Slice trialDivisors layout 60 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_1048576 : BitSieve.Slice trialDivisors layout 60 1048576 90920 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask60 : layout.CheckedRange 60 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1139496) (by decide +kernel) ((slice60_0.append slice60_262144).append (slice60_524288.append (slice60_786432.append slice60_1048576)))

private theorem slice61_0 : BitSieve.Slice trialDivisors layout 61 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_262144 : BitSieve.Slice trialDivisors layout 61 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_524288 : BitSieve.Slice trialDivisors layout 61 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_786432 : BitSieve.Slice trialDivisors layout 61 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_1048576 : BitSieve.Slice trialDivisors layout 61 1048576 92059 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask61 : layout.CheckedRange 61 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1140635) (by decide +kernel) ((slice61_0.append slice61_262144).append (slice61_524288.append (slice61_786432.append slice61_1048576)))

private theorem slice62_0 : BitSieve.Slice trialDivisors layout 62 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_262144 : BitSieve.Slice trialDivisors layout 62 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_524288 : BitSieve.Slice trialDivisors layout 62 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_786432 : BitSieve.Slice trialDivisors layout 62 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_1048576 : BitSieve.Slice trialDivisors layout 62 1048576 93199 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask62 : layout.CheckedRange 62 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1141775) (by decide +kernel) ((slice62_0.append slice62_262144).append (slice62_524288.append (slice62_786432.append slice62_1048576)))

private theorem slice63_0 : BitSieve.Slice trialDivisors layout 63 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_262144 : BitSieve.Slice trialDivisors layout 63 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_524288 : BitSieve.Slice trialDivisors layout 63 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_786432 : BitSieve.Slice trialDivisors layout 63 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_1048576 : BitSieve.Slice trialDivisors layout 63 1048576 94342 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask63 : layout.CheckedRange 63 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1142918) (by decide +kernel) ((slice63_0.append slice63_262144).append (slice63_524288.append (slice63_786432.append slice63_1048576)))

theorem windowRange56 : layout.CheckedRange 56 8 :=
  (((mask56.append mask57).append (mask58.append mask59)).append ((mask60.append mask61).append (mask62.append mask63)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart34
