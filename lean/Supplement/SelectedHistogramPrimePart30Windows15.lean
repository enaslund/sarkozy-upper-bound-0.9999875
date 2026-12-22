module

public import Supplement.SelectedHistogramPrimePart30Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart30

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice120_0 : BitSieve.Slice trialDivisors layout 120 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_262144 : BitSieve.Slice trialDivisors layout 120 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_524288 : BitSieve.Slice trialDivisors layout 120 524288 80971 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask120 : layout.CheckedRange 120 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 605259) (by decide +kernel) (slice120_0.append (slice120_262144.append slice120_524288))

private theorem slice121_0 : BitSieve.Slice trialDivisors layout 121 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_262144 : BitSieve.Slice trialDivisors layout 121 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_524288 : BitSieve.Slice trialDivisors layout 121 524288 81577 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask121 : layout.CheckedRange 121 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 605865) (by decide +kernel) (slice121_0.append (slice121_262144.append slice121_524288))

private theorem slice122_0 : BitSieve.Slice trialDivisors layout 122 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_262144 : BitSieve.Slice trialDivisors layout 122 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_524288 : BitSieve.Slice trialDivisors layout 122 524288 82182 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask122 : layout.CheckedRange 122 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 606470) (by decide +kernel) (slice122_0.append (slice122_262144.append slice122_524288))

private theorem slice123_0 : BitSieve.Slice trialDivisors layout 123 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_262144 : BitSieve.Slice trialDivisors layout 123 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_524288 : BitSieve.Slice trialDivisors layout 123 524288 82789 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask123 : layout.CheckedRange 123 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 607077) (by decide +kernel) (slice123_0.append (slice123_262144.append slice123_524288))

private theorem slice124_0 : BitSieve.Slice trialDivisors layout 124 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_262144 : BitSieve.Slice trialDivisors layout 124 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_524288 : BitSieve.Slice trialDivisors layout 124 524288 83396 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask124 : layout.CheckedRange 124 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 607684) (by decide +kernel) (slice124_0.append (slice124_262144.append slice124_524288))

private theorem slice125_0 : BitSieve.Slice trialDivisors layout 125 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_262144 : BitSieve.Slice trialDivisors layout 125 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_524288 : BitSieve.Slice trialDivisors layout 125 524288 84004 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask125 : layout.CheckedRange 125 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 608292) (by decide +kernel) (slice125_0.append (slice125_262144.append slice125_524288))

private theorem slice126_0 : BitSieve.Slice trialDivisors layout 126 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_262144 : BitSieve.Slice trialDivisors layout 126 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_524288 : BitSieve.Slice trialDivisors layout 126 524288 84612 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask126 : layout.CheckedRange 126 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 608900) (by decide +kernel) (slice126_0.append (slice126_262144.append slice126_524288))

private theorem slice127_0 : BitSieve.Slice trialDivisors layout 127 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_262144 : BitSieve.Slice trialDivisors layout 127 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_524288 : BitSieve.Slice trialDivisors layout 127 524288 85221 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask127 : layout.CheckedRange 127 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 609509) (by decide +kernel) (slice127_0.append (slice127_262144.append slice127_524288))

theorem windowRange120 : layout.CheckedRange 120 8 :=
  (((mask120.append mask121).append (mask122.append mask123)).append ((mask124.append mask125).append (mask126.append mask127)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart30
