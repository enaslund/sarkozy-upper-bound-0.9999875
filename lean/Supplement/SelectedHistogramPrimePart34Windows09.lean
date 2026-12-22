module

public import Supplement.SelectedHistogramPrimePart34Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart34

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice72_0 : BitSieve.Slice trialDivisors layout 72 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_262144 : BitSieve.Slice trialDivisors layout 72 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_524288 : BitSieve.Slice trialDivisors layout 72 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_786432 : BitSieve.Slice trialDivisors layout 72 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_1048576 : BitSieve.Slice trialDivisors layout 72 1048576 104669 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask72 : layout.CheckedRange 72 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1153245) (by decide +kernel) ((slice72_0.append slice72_262144).append (slice72_524288.append (slice72_786432.append slice72_1048576)))

private theorem slice73_0 : BitSieve.Slice trialDivisors layout 73 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_262144 : BitSieve.Slice trialDivisors layout 73 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_524288 : BitSieve.Slice trialDivisors layout 73 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_786432 : BitSieve.Slice trialDivisors layout 73 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_1048576 : BitSieve.Slice trialDivisors layout 73 1048576 105822 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask73 : layout.CheckedRange 73 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1154398) (by decide +kernel) ((slice73_0.append slice73_262144).append (slice73_524288.append (slice73_786432.append slice73_1048576)))

private theorem slice74_0 : BitSieve.Slice trialDivisors layout 74 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_262144 : BitSieve.Slice trialDivisors layout 74 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_524288 : BitSieve.Slice trialDivisors layout 74 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_786432 : BitSieve.Slice trialDivisors layout 74 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_1048576 : BitSieve.Slice trialDivisors layout 74 1048576 106977 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask74 : layout.CheckedRange 74 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1155553) (by decide +kernel) ((slice74_0.append slice74_262144).append (slice74_524288.append (slice74_786432.append slice74_1048576)))

private theorem slice75_0 : BitSieve.Slice trialDivisors layout 75 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_262144 : BitSieve.Slice trialDivisors layout 75 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_524288 : BitSieve.Slice trialDivisors layout 75 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_786432 : BitSieve.Slice trialDivisors layout 75 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_1048576 : BitSieve.Slice trialDivisors layout 75 1048576 108132 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask75 : layout.CheckedRange 75 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1156708) (by decide +kernel) ((slice75_0.append slice75_262144).append (slice75_524288.append (slice75_786432.append slice75_1048576)))

private theorem slice76_0 : BitSieve.Slice trialDivisors layout 76 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_262144 : BitSieve.Slice trialDivisors layout 76 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_524288 : BitSieve.Slice trialDivisors layout 76 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_786432 : BitSieve.Slice trialDivisors layout 76 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_1048576 : BitSieve.Slice trialDivisors layout 76 1048576 109288 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask76 : layout.CheckedRange 76 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1157864) (by decide +kernel) ((slice76_0.append slice76_262144).append (slice76_524288.append (slice76_786432.append slice76_1048576)))

private theorem slice77_0 : BitSieve.Slice trialDivisors layout 77 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_262144 : BitSieve.Slice trialDivisors layout 77 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_524288 : BitSieve.Slice trialDivisors layout 77 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_786432 : BitSieve.Slice trialDivisors layout 77 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_1048576 : BitSieve.Slice trialDivisors layout 77 1048576 110447 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask77 : layout.CheckedRange 77 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1159023) (by decide +kernel) ((slice77_0.append slice77_262144).append (slice77_524288.append (slice77_786432.append slice77_1048576)))

private theorem slice78_0 : BitSieve.Slice trialDivisors layout 78 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_262144 : BitSieve.Slice trialDivisors layout 78 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_524288 : BitSieve.Slice trialDivisors layout 78 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_786432 : BitSieve.Slice trialDivisors layout 78 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_1048576 : BitSieve.Slice trialDivisors layout 78 1048576 111605 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask78 : layout.CheckedRange 78 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1160181) (by decide +kernel) ((slice78_0.append slice78_262144).append (slice78_524288.append (slice78_786432.append slice78_1048576)))

private theorem slice79_0 : BitSieve.Slice trialDivisors layout 79 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_262144 : BitSieve.Slice trialDivisors layout 79 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_524288 : BitSieve.Slice trialDivisors layout 79 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_786432 : BitSieve.Slice trialDivisors layout 79 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_1048576 : BitSieve.Slice trialDivisors layout 79 1048576 112766 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask79 : layout.CheckedRange 79 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1161342) (by decide +kernel) ((slice79_0.append slice79_262144).append (slice79_524288.append (slice79_786432.append slice79_1048576)))

theorem windowRange72 : layout.CheckedRange 72 8 :=
  (((mask72.append mask73).append (mask74.append mask75)).append ((mask76.append mask77).append (mask78.append mask79)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart34
