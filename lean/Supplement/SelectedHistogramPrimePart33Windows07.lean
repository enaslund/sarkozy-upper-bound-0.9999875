module

public import Supplement.SelectedHistogramPrimePart33Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart33

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice56_0 : BitSieve.Slice trialDivisors layout 56 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_262144 : BitSieve.Slice trialDivisors layout 56 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_524288 : BitSieve.Slice trialDivisors layout 56 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_786432 : BitSieve.Slice trialDivisors layout 56 786432 168298 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask56 : layout.CheckedRange 56 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 954730) (by decide +kernel) ((slice56_0.append slice56_262144).append (slice56_524288.append slice56_786432))

private theorem slice57_0 : BitSieve.Slice trialDivisors layout 57 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_262144 : BitSieve.Slice trialDivisors layout 57 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_524288 : BitSieve.Slice trialDivisors layout 57 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_786432 : BitSieve.Slice trialDivisors layout 57 786432 169254 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask57 : layout.CheckedRange 57 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 955686) (by decide +kernel) ((slice57_0.append slice57_262144).append (slice57_524288.append slice57_786432))

private theorem slice58_0 : BitSieve.Slice trialDivisors layout 58 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_262144 : BitSieve.Slice trialDivisors layout 58 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_524288 : BitSieve.Slice trialDivisors layout 58 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_786432 : BitSieve.Slice trialDivisors layout 58 786432 170209 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask58 : layout.CheckedRange 58 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 956641) (by decide +kernel) ((slice58_0.append slice58_262144).append (slice58_524288.append slice58_786432))

private theorem slice59_0 : BitSieve.Slice trialDivisors layout 59 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_262144 : BitSieve.Slice trialDivisors layout 59 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_524288 : BitSieve.Slice trialDivisors layout 59 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_786432 : BitSieve.Slice trialDivisors layout 59 786432 171165 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask59 : layout.CheckedRange 59 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 957597) (by decide +kernel) ((slice59_0.append slice59_262144).append (slice59_524288.append slice59_786432))

private theorem slice60_0 : BitSieve.Slice trialDivisors layout 60 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_262144 : BitSieve.Slice trialDivisors layout 60 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_524288 : BitSieve.Slice trialDivisors layout 60 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_786432 : BitSieve.Slice trialDivisors layout 60 786432 172124 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask60 : layout.CheckedRange 60 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 958556) (by decide +kernel) ((slice60_0.append slice60_262144).append (slice60_524288.append slice60_786432))

private theorem slice61_0 : BitSieve.Slice trialDivisors layout 61 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_262144 : BitSieve.Slice trialDivisors layout 61 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_524288 : BitSieve.Slice trialDivisors layout 61 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_786432 : BitSieve.Slice trialDivisors layout 61 786432 173082 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask61 : layout.CheckedRange 61 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 959514) (by decide +kernel) ((slice61_0.append slice61_262144).append (slice61_524288.append slice61_786432))

private theorem slice62_0 : BitSieve.Slice trialDivisors layout 62 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_262144 : BitSieve.Slice trialDivisors layout 62 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_524288 : BitSieve.Slice trialDivisors layout 62 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_786432 : BitSieve.Slice trialDivisors layout 62 786432 174041 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask62 : layout.CheckedRange 62 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 960473) (by decide +kernel) ((slice62_0.append slice62_262144).append (slice62_524288.append slice62_786432))

private theorem slice63_0 : BitSieve.Slice trialDivisors layout 63 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_262144 : BitSieve.Slice trialDivisors layout 63 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_524288 : BitSieve.Slice trialDivisors layout 63 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_786432 : BitSieve.Slice trialDivisors layout 63 786432 175002 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask63 : layout.CheckedRange 63 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 961434) (by decide +kernel) ((slice63_0.append slice63_262144).append (slice63_524288.append slice63_786432))

theorem windowRange56 : layout.CheckedRange 56 8 :=
  (((mask56.append mask57).append (mask58.append mask59)).append ((mask60.append mask61).append (mask62.append mask63)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart33
