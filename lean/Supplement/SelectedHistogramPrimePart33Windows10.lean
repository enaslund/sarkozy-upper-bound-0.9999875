module

public import Supplement.SelectedHistogramPrimePart33Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart33

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice80_0 : BitSieve.Slice trialDivisors layout 80 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_262144 : BitSieve.Slice trialDivisors layout 80 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_524288 : BitSieve.Slice trialDivisors layout 80 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_786432 : BitSieve.Slice trialDivisors layout 80 786432 191477 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask80 : layout.CheckedRange 80 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 977909) (by decide +kernel) ((slice80_0.append slice80_262144).append (slice80_524288.append slice80_786432))

private theorem slice81_0 : BitSieve.Slice trialDivisors layout 81 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_262144 : BitSieve.Slice trialDivisors layout 81 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_524288 : BitSieve.Slice trialDivisors layout 81 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_786432 : BitSieve.Slice trialDivisors layout 81 786432 192456 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask81 : layout.CheckedRange 81 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 978888) (by decide +kernel) ((slice81_0.append slice81_262144).append (slice81_524288.append slice81_786432))

private theorem slice82_0 : BitSieve.Slice trialDivisors layout 82 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_262144 : BitSieve.Slice trialDivisors layout 82 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_524288 : BitSieve.Slice trialDivisors layout 82 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_786432 : BitSieve.Slice trialDivisors layout 82 786432 193434 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask82 : layout.CheckedRange 82 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 979866) (by decide +kernel) ((slice82_0.append slice82_262144).append (slice82_524288.append slice82_786432))

private theorem slice83_0 : BitSieve.Slice trialDivisors layout 83 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_262144 : BitSieve.Slice trialDivisors layout 83 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_524288 : BitSieve.Slice trialDivisors layout 83 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_786432 : BitSieve.Slice trialDivisors layout 83 786432 194415 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask83 : layout.CheckedRange 83 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 980847) (by decide +kernel) ((slice83_0.append slice83_262144).append (slice83_524288.append slice83_786432))

private theorem slice84_0 : BitSieve.Slice trialDivisors layout 84 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_262144 : BitSieve.Slice trialDivisors layout 84 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_524288 : BitSieve.Slice trialDivisors layout 84 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_786432 : BitSieve.Slice trialDivisors layout 84 786432 195395 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask84 : layout.CheckedRange 84 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 981827) (by decide +kernel) ((slice84_0.append slice84_262144).append (slice84_524288.append slice84_786432))

private theorem slice85_0 : BitSieve.Slice trialDivisors layout 85 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_262144 : BitSieve.Slice trialDivisors layout 85 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_524288 : BitSieve.Slice trialDivisors layout 85 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_786432 : BitSieve.Slice trialDivisors layout 85 786432 196377 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask85 : layout.CheckedRange 85 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 982809) (by decide +kernel) ((slice85_0.append slice85_262144).append (slice85_524288.append slice85_786432))

private theorem slice86_0 : BitSieve.Slice trialDivisors layout 86 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_262144 : BitSieve.Slice trialDivisors layout 86 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_524288 : BitSieve.Slice trialDivisors layout 86 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_786432 : BitSieve.Slice trialDivisors layout 86 786432 197360 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask86 : layout.CheckedRange 86 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 983792) (by decide +kernel) ((slice86_0.append slice86_262144).append (slice86_524288.append slice86_786432))

private theorem slice87_0 : BitSieve.Slice trialDivisors layout 87 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_262144 : BitSieve.Slice trialDivisors layout 87 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_524288 : BitSieve.Slice trialDivisors layout 87 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_786432 : BitSieve.Slice trialDivisors layout 87 786432 198343 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask87 : layout.CheckedRange 87 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 984775) (by decide +kernel) ((slice87_0.append slice87_262144).append (slice87_524288.append slice87_786432))

theorem windowRange80 : layout.CheckedRange 80 8 :=
  (((mask80.append mask81).append (mask82.append mask83)).append ((mask84.append mask85).append (mask86.append mask87)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart33
