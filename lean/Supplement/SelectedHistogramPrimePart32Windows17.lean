module

public import Supplement.SelectedHistogramPrimePart32Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart32

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice136_0 : BitSieve.Slice trialDivisors layout 136 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_262144 : BitSieve.Slice trialDivisors layout 136 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_524288 : BitSieve.Slice trialDivisors layout 136 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_786432 : BitSieve.Slice trialDivisors layout 136 786432 82683 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask136 : layout.CheckedRange 136 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 869115) (by decide +kernel) ((slice136_0.append slice136_262144).append (slice136_524288.append slice136_786432))

private theorem slice137_0 : BitSieve.Slice trialDivisors layout 137 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_262144 : BitSieve.Slice trialDivisors layout 137 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_524288 : BitSieve.Slice trialDivisors layout 137 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_786432 : BitSieve.Slice trialDivisors layout 137 786432 83553 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask137 : layout.CheckedRange 137 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 869985) (by decide +kernel) ((slice137_0.append slice137_262144).append (slice137_524288.append slice137_786432))

private theorem slice138_0 : BitSieve.Slice trialDivisors layout 138 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_262144 : BitSieve.Slice trialDivisors layout 138 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_524288 : BitSieve.Slice trialDivisors layout 138 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_786432 : BitSieve.Slice trialDivisors layout 138 786432 84423 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask138 : layout.CheckedRange 138 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 870855) (by decide +kernel) ((slice138_0.append slice138_262144).append (slice138_524288.append slice138_786432))

private theorem slice139_0 : BitSieve.Slice trialDivisors layout 139 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_262144 : BitSieve.Slice trialDivisors layout 139 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_524288 : BitSieve.Slice trialDivisors layout 139 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_786432 : BitSieve.Slice trialDivisors layout 139 786432 85293 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask139 : layout.CheckedRange 139 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 871725) (by decide +kernel) ((slice139_0.append slice139_262144).append (slice139_524288.append slice139_786432))

private theorem slice140_0 : BitSieve.Slice trialDivisors layout 140 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_262144 : BitSieve.Slice trialDivisors layout 140 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_524288 : BitSieve.Slice trialDivisors layout 140 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_786432 : BitSieve.Slice trialDivisors layout 140 786432 86166 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask140 : layout.CheckedRange 140 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 872598) (by decide +kernel) ((slice140_0.append slice140_262144).append (slice140_524288.append slice140_786432))

private theorem slice141_0 : BitSieve.Slice trialDivisors layout 141 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_262144 : BitSieve.Slice trialDivisors layout 141 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_524288 : BitSieve.Slice trialDivisors layout 141 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_786432 : BitSieve.Slice trialDivisors layout 141 786432 87038 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask141 : layout.CheckedRange 141 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 873470) (by decide +kernel) ((slice141_0.append slice141_262144).append (slice141_524288.append slice141_786432))

private theorem slice142_0 : BitSieve.Slice trialDivisors layout 142 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_262144 : BitSieve.Slice trialDivisors layout 142 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_524288 : BitSieve.Slice trialDivisors layout 142 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_786432 : BitSieve.Slice trialDivisors layout 142 786432 87911 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask142 : layout.CheckedRange 142 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 874343) (by decide +kernel) ((slice142_0.append slice142_262144).append (slice142_524288.append slice142_786432))

private theorem slice143_0 : BitSieve.Slice trialDivisors layout 143 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_262144 : BitSieve.Slice trialDivisors layout 143 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_524288 : BitSieve.Slice trialDivisors layout 143 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_786432 : BitSieve.Slice trialDivisors layout 143 786432 88786 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask143 : layout.CheckedRange 143 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 875218) (by decide +kernel) ((slice143_0.append slice143_262144).append (slice143_524288.append slice143_786432))

theorem windowRange136 : layout.CheckedRange 136 8 :=
  (((mask136.append mask137).append (mask138.append mask139)).append ((mask140.append mask141).append (mask142.append mask143)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart32
