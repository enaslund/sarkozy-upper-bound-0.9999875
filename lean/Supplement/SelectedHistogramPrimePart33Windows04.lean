module

public import Supplement.SelectedHistogramPrimePart33Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart33

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice32_0 : BitSieve.Slice trialDivisors layout 32 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_262144 : BitSieve.Slice trialDivisors layout 32 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_524288 : BitSieve.Slice trialDivisors layout 32 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_786432 : BitSieve.Slice trialDivisors layout 32 786432 145669 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask32 : layout.CheckedRange 32 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 932101) (by decide +kernel) ((slice32_0.append slice32_262144).append (slice32_524288.append slice32_786432))

private theorem slice33_0 : BitSieve.Slice trialDivisors layout 33 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_262144 : BitSieve.Slice trialDivisors layout 33 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_524288 : BitSieve.Slice trialDivisors layout 33 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_786432 : BitSieve.Slice trialDivisors layout 33 786432 146601 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask33 : layout.CheckedRange 33 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 933033) (by decide +kernel) ((slice33_0.append slice33_262144).append (slice33_524288.append slice33_786432))

private theorem slice34_0 : BitSieve.Slice trialDivisors layout 34 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_262144 : BitSieve.Slice trialDivisors layout 34 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_524288 : BitSieve.Slice trialDivisors layout 34 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_786432 : BitSieve.Slice trialDivisors layout 34 786432 147534 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask34 : layout.CheckedRange 34 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 933966) (by decide +kernel) ((slice34_0.append slice34_262144).append (slice34_524288.append slice34_786432))

private theorem slice35_0 : BitSieve.Slice trialDivisors layout 35 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_262144 : BitSieve.Slice trialDivisors layout 35 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_524288 : BitSieve.Slice trialDivisors layout 35 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_786432 : BitSieve.Slice trialDivisors layout 35 786432 148468 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask35 : layout.CheckedRange 35 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 934900) (by decide +kernel) ((slice35_0.append slice35_262144).append (slice35_524288.append slice35_786432))

private theorem slice36_0 : BitSieve.Slice trialDivisors layout 36 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_262144 : BitSieve.Slice trialDivisors layout 36 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_524288 : BitSieve.Slice trialDivisors layout 36 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_786432 : BitSieve.Slice trialDivisors layout 36 786432 149403 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask36 : layout.CheckedRange 36 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 935835) (by decide +kernel) ((slice36_0.append slice36_262144).append (slice36_524288.append slice36_786432))

private theorem slice37_0 : BitSieve.Slice trialDivisors layout 37 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_262144 : BitSieve.Slice trialDivisors layout 37 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_524288 : BitSieve.Slice trialDivisors layout 37 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_786432 : BitSieve.Slice trialDivisors layout 37 786432 150339 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask37 : layout.CheckedRange 37 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 936771) (by decide +kernel) ((slice37_0.append slice37_262144).append (slice37_524288.append slice37_786432))

private theorem slice38_0 : BitSieve.Slice trialDivisors layout 38 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_262144 : BitSieve.Slice trialDivisors layout 38 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_524288 : BitSieve.Slice trialDivisors layout 38 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_786432 : BitSieve.Slice trialDivisors layout 38 786432 151276 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask38 : layout.CheckedRange 38 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 937708) (by decide +kernel) ((slice38_0.append slice38_262144).append (slice38_524288.append slice38_786432))

private theorem slice39_0 : BitSieve.Slice trialDivisors layout 39 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_262144 : BitSieve.Slice trialDivisors layout 39 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_524288 : BitSieve.Slice trialDivisors layout 39 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_786432 : BitSieve.Slice trialDivisors layout 39 786432 152213 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask39 : layout.CheckedRange 39 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 938645) (by decide +kernel) ((slice39_0.append slice39_262144).append (slice39_524288.append slice39_786432))

theorem windowRange32 : layout.CheckedRange 32 8 :=
  (((mask32.append mask33).append (mask34.append mask35)).append ((mask36.append mask37).append (mask38.append mask39)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart33
