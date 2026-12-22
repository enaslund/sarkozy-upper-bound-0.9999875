module

public import Supplement.SelectedHistogramPrimePart33Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart33

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice112_0 : BitSieve.Slice trialDivisors layout 112 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_262144 : BitSieve.Slice trialDivisors layout 112 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_524288 : BitSieve.Slice trialDivisors layout 112 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_786432 : BitSieve.Slice trialDivisors layout 112 786432 223260 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask112 : layout.CheckedRange 112 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1009692) (by decide +kernel) ((slice112_0.append slice112_262144).append (slice112_524288.append slice112_786432))

private theorem slice113_0 : BitSieve.Slice trialDivisors layout 113 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_262144 : BitSieve.Slice trialDivisors layout 113 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_524288 : BitSieve.Slice trialDivisors layout 113 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_786432 : BitSieve.Slice trialDivisors layout 113 786432 224271 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask113 : layout.CheckedRange 113 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1010703) (by decide +kernel) ((slice113_0.append slice113_262144).append (slice113_524288.append slice113_786432))

private theorem slice114_0 : BitSieve.Slice trialDivisors layout 114 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_262144 : BitSieve.Slice trialDivisors layout 114 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_524288 : BitSieve.Slice trialDivisors layout 114 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_786432 : BitSieve.Slice trialDivisors layout 114 786432 225281 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask114 : layout.CheckedRange 114 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1011713) (by decide +kernel) ((slice114_0.append slice114_262144).append (slice114_524288.append slice114_786432))

private theorem slice115_0 : BitSieve.Slice trialDivisors layout 115 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_262144 : BitSieve.Slice trialDivisors layout 115 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_524288 : BitSieve.Slice trialDivisors layout 115 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_786432 : BitSieve.Slice trialDivisors layout 115 786432 226292 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask115 : layout.CheckedRange 115 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1012724) (by decide +kernel) ((slice115_0.append slice115_262144).append (slice115_524288.append slice115_786432))

private theorem slice116_0 : BitSieve.Slice trialDivisors layout 116 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_262144 : BitSieve.Slice trialDivisors layout 116 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_524288 : BitSieve.Slice trialDivisors layout 116 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_786432 : BitSieve.Slice trialDivisors layout 116 786432 227306 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask116 : layout.CheckedRange 116 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1013738) (by decide +kernel) ((slice116_0.append slice116_262144).append (slice116_524288.append slice116_786432))

private theorem slice117_0 : BitSieve.Slice trialDivisors layout 117 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_262144 : BitSieve.Slice trialDivisors layout 117 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_524288 : BitSieve.Slice trialDivisors layout 117 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_786432 : BitSieve.Slice trialDivisors layout 117 786432 228319 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask117 : layout.CheckedRange 117 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1014751) (by decide +kernel) ((slice117_0.append slice117_262144).append (slice117_524288.append slice117_786432))

private theorem slice118_0 : BitSieve.Slice trialDivisors layout 118 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_262144 : BitSieve.Slice trialDivisors layout 118 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_524288 : BitSieve.Slice trialDivisors layout 118 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_786432 : BitSieve.Slice trialDivisors layout 118 786432 229334 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask118 : layout.CheckedRange 118 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1015766) (by decide +kernel) ((slice118_0.append slice118_262144).append (slice118_524288.append slice118_786432))

private theorem slice119_0 : BitSieve.Slice trialDivisors layout 119 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_262144 : BitSieve.Slice trialDivisors layout 119 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_524288 : BitSieve.Slice trialDivisors layout 119 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_786432 : BitSieve.Slice trialDivisors layout 119 786432 230349 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask119 : layout.CheckedRange 119 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1016781) (by decide +kernel) ((slice119_0.append slice119_262144).append (slice119_524288.append slice119_786432))

theorem windowRange112 : layout.CheckedRange 112 8 :=
  (((mask112.append mask113).append (mask114.append mask115)).append ((mask116.append mask117).append (mask118.append mask119)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart33
