module

public import Supplement.SelectedHistogramPrimePart30Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart30

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice64_0 : BitSieve.Slice trialDivisors layout 64 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_262144 : BitSieve.Slice trialDivisors layout 64 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_524288 : BitSieve.Slice trialDivisors layout 64 524288 48025 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask64 : layout.CheckedRange 64 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 572313) (by decide +kernel) (slice64_0.append (slice64_262144.append slice64_524288))

private theorem slice65_0 : BitSieve.Slice trialDivisors layout 65 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_262144 : BitSieve.Slice trialDivisors layout 65 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_524288 : BitSieve.Slice trialDivisors layout 65 524288 48596 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask65 : layout.CheckedRange 65 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 572884) (by decide +kernel) (slice65_0.append (slice65_262144.append slice65_524288))

private theorem slice66_0 : BitSieve.Slice trialDivisors layout 66 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_262144 : BitSieve.Slice trialDivisors layout 66 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_524288 : BitSieve.Slice trialDivisors layout 66 524288 49170 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask66 : layout.CheckedRange 66 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 573458) (by decide +kernel) (slice66_0.append (slice66_262144.append slice66_524288))

private theorem slice67_0 : BitSieve.Slice trialDivisors layout 67 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_262144 : BitSieve.Slice trialDivisors layout 67 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_524288 : BitSieve.Slice trialDivisors layout 67 524288 49743 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask67 : layout.CheckedRange 67 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 574031) (by decide +kernel) (slice67_0.append (slice67_262144.append slice67_524288))

private theorem slice68_0 : BitSieve.Slice trialDivisors layout 68 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_262144 : BitSieve.Slice trialDivisors layout 68 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_524288 : BitSieve.Slice trialDivisors layout 68 524288 50317 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask68 : layout.CheckedRange 68 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 574605) (by decide +kernel) (slice68_0.append (slice68_262144.append slice68_524288))

private theorem slice69_0 : BitSieve.Slice trialDivisors layout 69 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_262144 : BitSieve.Slice trialDivisors layout 69 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_524288 : BitSieve.Slice trialDivisors layout 69 524288 50891 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask69 : layout.CheckedRange 69 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 575179) (by decide +kernel) (slice69_0.append (slice69_262144.append slice69_524288))

private theorem slice70_0 : BitSieve.Slice trialDivisors layout 70 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_262144 : BitSieve.Slice trialDivisors layout 70 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_524288 : BitSieve.Slice trialDivisors layout 70 524288 51467 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask70 : layout.CheckedRange 70 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 575755) (by decide +kernel) (slice70_0.append (slice70_262144.append slice70_524288))

private theorem slice71_0 : BitSieve.Slice trialDivisors layout 71 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_262144 : BitSieve.Slice trialDivisors layout 71 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_524288 : BitSieve.Slice trialDivisors layout 71 524288 52043 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask71 : layout.CheckedRange 71 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 576331) (by decide +kernel) (slice71_0.append (slice71_262144.append slice71_524288))

theorem windowRange64 : layout.CheckedRange 64 8 :=
  (((mask64.append mask65).append (mask66.append mask67)).append ((mask68.append mask69).append (mask70.append mask71)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart30
