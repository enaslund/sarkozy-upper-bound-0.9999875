module

public import Supplement.SelectedHistogramPrimePart31Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart31

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice112_0 : BitSieve.Slice trialDivisors layout 112 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_262144 : BitSieve.Slice trialDivisors layout 112 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_524288 : BitSieve.Slice trialDivisors layout 112 524288 189492 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask112 : layout.CheckedRange 112 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 713780) (by decide +kernel) (slice112_0.append (slice112_262144.append slice112_524288))

private theorem slice113_0 : BitSieve.Slice trialDivisors layout 113 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_262144 : BitSieve.Slice trialDivisors layout 113 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_524288 : BitSieve.Slice trialDivisors layout 113 524288 190205 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask113 : layout.CheckedRange 113 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 714493) (by decide +kernel) (slice113_0.append (slice113_262144.append slice113_524288))

private theorem slice114_0 : BitSieve.Slice trialDivisors layout 114 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_262144 : BitSieve.Slice trialDivisors layout 114 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_524288 : BitSieve.Slice trialDivisors layout 114 524288 190920 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask114 : layout.CheckedRange 114 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 715208) (by decide +kernel) (slice114_0.append (slice114_262144.append slice114_524288))

private theorem slice115_0 : BitSieve.Slice trialDivisors layout 115 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_262144 : BitSieve.Slice trialDivisors layout 115 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_524288 : BitSieve.Slice trialDivisors layout 115 524288 191636 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask115 : layout.CheckedRange 115 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 715924) (by decide +kernel) (slice115_0.append (slice115_262144.append slice115_524288))

private theorem slice116_0 : BitSieve.Slice trialDivisors layout 116 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_262144 : BitSieve.Slice trialDivisors layout 116 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_524288 : BitSieve.Slice trialDivisors layout 116 524288 192351 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask116 : layout.CheckedRange 116 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 716639) (by decide +kernel) (slice116_0.append (slice116_262144.append slice116_524288))

private theorem slice117_0 : BitSieve.Slice trialDivisors layout 117 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_262144 : BitSieve.Slice trialDivisors layout 117 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_524288 : BitSieve.Slice trialDivisors layout 117 524288 193068 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask117 : layout.CheckedRange 117 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 717356) (by decide +kernel) (slice117_0.append (slice117_262144.append slice117_524288))

private theorem slice118_0 : BitSieve.Slice trialDivisors layout 118 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_262144 : BitSieve.Slice trialDivisors layout 118 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_524288 : BitSieve.Slice trialDivisors layout 118 524288 193786 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask118 : layout.CheckedRange 118 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 718074) (by decide +kernel) (slice118_0.append (slice118_262144.append slice118_524288))

private theorem slice119_0 : BitSieve.Slice trialDivisors layout 119 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_262144 : BitSieve.Slice trialDivisors layout 119 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_524288 : BitSieve.Slice trialDivisors layout 119 524288 194503 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask119 : layout.CheckedRange 119 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 718791) (by decide +kernel) (slice119_0.append (slice119_262144.append slice119_524288))

theorem windowRange112 : layout.CheckedRange 112 8 :=
  (((mask112.append mask113).append (mask114.append mask115)).append ((mask116.append mask117).append (mask118.append mask119)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart31
