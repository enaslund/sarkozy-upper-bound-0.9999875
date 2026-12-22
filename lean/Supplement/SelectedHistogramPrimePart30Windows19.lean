module

public import Supplement.SelectedHistogramPrimePart30Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart30

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice152_0 : BitSieve.Slice trialDivisors layout 152 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_262144 : BitSieve.Slice trialDivisors layout 152 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_524288 : BitSieve.Slice trialDivisors layout 152 524288 100643 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask152 : layout.CheckedRange 152 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 624931) (by decide +kernel) (slice152_0.append (slice152_262144.append slice152_524288))

private theorem slice153_0 : BitSieve.Slice trialDivisors layout 153 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_262144 : BitSieve.Slice trialDivisors layout 153 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_524288 : BitSieve.Slice trialDivisors layout 153 524288 101268 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask153 : layout.CheckedRange 153 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 625556) (by decide +kernel) (slice153_0.append (slice153_262144.append slice153_524288))

private theorem slice154_0 : BitSieve.Slice trialDivisors layout 154 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_262144 : BitSieve.Slice trialDivisors layout 154 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_524288 : BitSieve.Slice trialDivisors layout 154 524288 101894 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask154 : layout.CheckedRange 154 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 626182) (by decide +kernel) (slice154_0.append (slice154_262144.append slice154_524288))

private theorem slice155_0 : BitSieve.Slice trialDivisors layout 155 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_262144 : BitSieve.Slice trialDivisors layout 155 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_524288 : BitSieve.Slice trialDivisors layout 155 524288 102519 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask155 : layout.CheckedRange 155 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 626807) (by decide +kernel) (slice155_0.append (slice155_262144.append slice155_524288))

private theorem slice156_0 : BitSieve.Slice trialDivisors layout 156 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_262144 : BitSieve.Slice trialDivisors layout 156 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_524288 : BitSieve.Slice trialDivisors layout 156 524288 103147 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask156 : layout.CheckedRange 156 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 627435) (by decide +kernel) (slice156_0.append (slice156_262144.append slice156_524288))

private theorem slice157_0 : BitSieve.Slice trialDivisors layout 157 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_262144 : BitSieve.Slice trialDivisors layout 157 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_524288 : BitSieve.Slice trialDivisors layout 157 524288 103774 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask157 : layout.CheckedRange 157 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 628062) (by decide +kernel) (slice157_0.append (slice157_262144.append slice157_524288))

private theorem slice158_0 : BitSieve.Slice trialDivisors layout 158 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_262144 : BitSieve.Slice trialDivisors layout 158 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_524288 : BitSieve.Slice trialDivisors layout 158 524288 104402 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask158 : layout.CheckedRange 158 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 628690) (by decide +kernel) (slice158_0.append (slice158_262144.append slice158_524288))

private theorem slice159_0 : BitSieve.Slice trialDivisors layout 159 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_262144 : BitSieve.Slice trialDivisors layout 159 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_524288 : BitSieve.Slice trialDivisors layout 159 524288 105030 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask159 : layout.CheckedRange 159 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 629318) (by decide +kernel) (slice159_0.append (slice159_262144.append slice159_524288))

theorem windowRange152 : layout.CheckedRange 152 8 :=
  (((mask152.append mask153).append (mask154.append mask155)).append ((mask156.append mask157).append (mask158.append mask159)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart30
