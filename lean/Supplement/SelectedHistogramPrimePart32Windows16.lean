module

public import Supplement.SelectedHistogramPrimePart32Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart32

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice128_0 : BitSieve.Slice trialDivisors layout 128 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_262144 : BitSieve.Slice trialDivisors layout 128 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_524288 : BitSieve.Slice trialDivisors layout 128 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_786432 : BitSieve.Slice trialDivisors layout 128 786432 75762 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask128 : layout.CheckedRange 128 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 862194) (by decide +kernel) ((slice128_0.append slice128_262144).append (slice128_524288.append slice128_786432))

private theorem slice129_0 : BitSieve.Slice trialDivisors layout 129 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_262144 : BitSieve.Slice trialDivisors layout 129 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_524288 : BitSieve.Slice trialDivisors layout 129 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_786432 : BitSieve.Slice trialDivisors layout 129 786432 76624 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask129 : layout.CheckedRange 129 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 863056) (by decide +kernel) ((slice129_0.append slice129_262144).append (slice129_524288.append slice129_786432))

private theorem slice130_0 : BitSieve.Slice trialDivisors layout 130 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_262144 : BitSieve.Slice trialDivisors layout 130 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_524288 : BitSieve.Slice trialDivisors layout 130 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_786432 : BitSieve.Slice trialDivisors layout 130 786432 77487 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask130 : layout.CheckedRange 130 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 863919) (by decide +kernel) ((slice130_0.append slice130_262144).append (slice130_524288.append slice130_786432))

private theorem slice131_0 : BitSieve.Slice trialDivisors layout 131 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_262144 : BitSieve.Slice trialDivisors layout 131 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_524288 : BitSieve.Slice trialDivisors layout 131 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_786432 : BitSieve.Slice trialDivisors layout 131 786432 78351 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask131 : layout.CheckedRange 131 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 864783) (by decide +kernel) ((slice131_0.append slice131_262144).append (slice131_524288.append slice131_786432))

private theorem slice132_0 : BitSieve.Slice trialDivisors layout 132 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_262144 : BitSieve.Slice trialDivisors layout 132 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_524288 : BitSieve.Slice trialDivisors layout 132 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_786432 : BitSieve.Slice trialDivisors layout 132 786432 79216 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask132 : layout.CheckedRange 132 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 865648) (by decide +kernel) ((slice132_0.append slice132_262144).append (slice132_524288.append slice132_786432))

private theorem slice133_0 : BitSieve.Slice trialDivisors layout 133 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_262144 : BitSieve.Slice trialDivisors layout 133 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_524288 : BitSieve.Slice trialDivisors layout 133 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_786432 : BitSieve.Slice trialDivisors layout 133 786432 80081 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask133 : layout.CheckedRange 133 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 866513) (by decide +kernel) ((slice133_0.append slice133_262144).append (slice133_524288.append slice133_786432))

private theorem slice134_0 : BitSieve.Slice trialDivisors layout 134 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_262144 : BitSieve.Slice trialDivisors layout 134 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_524288 : BitSieve.Slice trialDivisors layout 134 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_786432 : BitSieve.Slice trialDivisors layout 134 786432 80948 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask134 : layout.CheckedRange 134 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 867380) (by decide +kernel) ((slice134_0.append slice134_262144).append (slice134_524288.append slice134_786432))

private theorem slice135_0 : BitSieve.Slice trialDivisors layout 135 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_262144 : BitSieve.Slice trialDivisors layout 135 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_524288 : BitSieve.Slice trialDivisors layout 135 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_786432 : BitSieve.Slice trialDivisors layout 135 786432 81816 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask135 : layout.CheckedRange 135 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 868248) (by decide +kernel) ((slice135_0.append slice135_262144).append (slice135_524288.append slice135_786432))

theorem windowRange128 : layout.CheckedRange 128 8 :=
  (((mask128.append mask129).append (mask130.append mask131)).append ((mask132.append mask133).append (mask134.append mask135)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart32
