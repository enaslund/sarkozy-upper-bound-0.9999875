module

public import Supplement.SelectedHistogramPrimePart32Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart32

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice152_0 : BitSieve.Slice trialDivisors layout 152 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_262144 : BitSieve.Slice trialDivisors layout 152 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_524288 : BitSieve.Slice trialDivisors layout 152 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_786432 : BitSieve.Slice trialDivisors layout 152 786432 96694 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask152 : layout.CheckedRange 152 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 883126) (by decide +kernel) ((slice152_0.append slice152_262144).append (slice152_524288.append slice152_786432))

private theorem slice153_0 : BitSieve.Slice trialDivisors layout 153 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_262144 : BitSieve.Slice trialDivisors layout 153 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_524288 : BitSieve.Slice trialDivisors layout 153 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_786432 : BitSieve.Slice trialDivisors layout 153 786432 97578 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask153 : layout.CheckedRange 153 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 884010) (by decide +kernel) ((slice153_0.append slice153_262144).append (slice153_524288.append slice153_786432))

private theorem slice154_0 : BitSieve.Slice trialDivisors layout 154 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_262144 : BitSieve.Slice trialDivisors layout 154 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_524288 : BitSieve.Slice trialDivisors layout 154 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_786432 : BitSieve.Slice trialDivisors layout 154 786432 98461 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask154 : layout.CheckedRange 154 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 884893) (by decide +kernel) ((slice154_0.append slice154_262144).append (slice154_524288.append slice154_786432))

private theorem slice155_0 : BitSieve.Slice trialDivisors layout 155 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_262144 : BitSieve.Slice trialDivisors layout 155 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_524288 : BitSieve.Slice trialDivisors layout 155 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_786432 : BitSieve.Slice trialDivisors layout 155 786432 99347 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask155 : layout.CheckedRange 155 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 885779) (by decide +kernel) ((slice155_0.append slice155_262144).append (slice155_524288.append slice155_786432))

private theorem slice156_0 : BitSieve.Slice trialDivisors layout 156 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_262144 : BitSieve.Slice trialDivisors layout 156 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_524288 : BitSieve.Slice trialDivisors layout 156 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_786432 : BitSieve.Slice trialDivisors layout 156 786432 100232 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask156 : layout.CheckedRange 156 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 886664) (by decide +kernel) ((slice156_0.append slice156_262144).append (slice156_524288.append slice156_786432))

private theorem slice157_0 : BitSieve.Slice trialDivisors layout 157 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_262144 : BitSieve.Slice trialDivisors layout 157 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_524288 : BitSieve.Slice trialDivisors layout 157 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_786432 : BitSieve.Slice trialDivisors layout 157 786432 101119 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask157 : layout.CheckedRange 157 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 887551) (by decide +kernel) ((slice157_0.append slice157_262144).append (slice157_524288.append slice157_786432))

private theorem slice158_0 : BitSieve.Slice trialDivisors layout 158 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_262144 : BitSieve.Slice trialDivisors layout 158 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_524288 : BitSieve.Slice trialDivisors layout 158 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_786432 : BitSieve.Slice trialDivisors layout 158 786432 102006 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask158 : layout.CheckedRange 158 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 888438) (by decide +kernel) ((slice158_0.append slice158_262144).append (slice158_524288.append slice158_786432))

private theorem slice159_0 : BitSieve.Slice trialDivisors layout 159 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_262144 : BitSieve.Slice trialDivisors layout 159 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_524288 : BitSieve.Slice trialDivisors layout 159 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_786432 : BitSieve.Slice trialDivisors layout 159 786432 102895 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask159 : layout.CheckedRange 159 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 889327) (by decide +kernel) ((slice159_0.append slice159_262144).append (slice159_524288.append slice159_786432))

theorem windowRange152 : layout.CheckedRange 152 8 :=
  (((mask152.append mask153).append (mask154.append mask155)).append ((mask156.append mask157).append (mask158.append mask159)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart32
