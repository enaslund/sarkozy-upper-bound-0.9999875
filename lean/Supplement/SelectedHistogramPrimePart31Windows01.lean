module

public import Supplement.SelectedHistogramPrimePart31Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart31

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice8_0 : BitSieve.Slice trialDivisors layout 8 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_262144 : BitSieve.Slice trialDivisors layout 8 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_524288 : BitSieve.Slice trialDivisors layout 8 524288 119022 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask8 : layout.CheckedRange 8 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 643310) (by decide +kernel) (slice8_0.append (slice8_262144.append slice8_524288))

private theorem slice9_0 : BitSieve.Slice trialDivisors layout 9 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_262144 : BitSieve.Slice trialDivisors layout 9 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_524288 : BitSieve.Slice trialDivisors layout 9 524288 119665 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask9 : layout.CheckedRange 9 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 643953) (by decide +kernel) (slice9_0.append (slice9_262144.append slice9_524288))

private theorem slice10_0 : BitSieve.Slice trialDivisors layout 10 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_262144 : BitSieve.Slice trialDivisors layout 10 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_524288 : BitSieve.Slice trialDivisors layout 10 524288 120309 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask10 : layout.CheckedRange 10 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 644597) (by decide +kernel) (slice10_0.append (slice10_262144.append slice10_524288))

private theorem slice11_0 : BitSieve.Slice trialDivisors layout 11 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_262144 : BitSieve.Slice trialDivisors layout 11 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_524288 : BitSieve.Slice trialDivisors layout 11 524288 120954 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask11 : layout.CheckedRange 11 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 645242) (by decide +kernel) (slice11_0.append (slice11_262144.append slice11_524288))

private theorem slice12_0 : BitSieve.Slice trialDivisors layout 12 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_262144 : BitSieve.Slice trialDivisors layout 12 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_524288 : BitSieve.Slice trialDivisors layout 12 524288 121599 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask12 : layout.CheckedRange 12 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 645887) (by decide +kernel) (slice12_0.append (slice12_262144.append slice12_524288))

private theorem slice13_0 : BitSieve.Slice trialDivisors layout 13 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_262144 : BitSieve.Slice trialDivisors layout 13 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_524288 : BitSieve.Slice trialDivisors layout 13 524288 122245 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask13 : layout.CheckedRange 13 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 646533) (by decide +kernel) (slice13_0.append (slice13_262144.append slice13_524288))

private theorem slice14_0 : BitSieve.Slice trialDivisors layout 14 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_262144 : BitSieve.Slice trialDivisors layout 14 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_524288 : BitSieve.Slice trialDivisors layout 14 524288 122892 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask14 : layout.CheckedRange 14 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 647180) (by decide +kernel) (slice14_0.append (slice14_262144.append slice14_524288))

private theorem slice15_0 : BitSieve.Slice trialDivisors layout 15 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_262144 : BitSieve.Slice trialDivisors layout 15 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_524288 : BitSieve.Slice trialDivisors layout 15 524288 123538 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask15 : layout.CheckedRange 15 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 647826) (by decide +kernel) (slice15_0.append (slice15_262144.append slice15_524288))

theorem windowRange8 : layout.CheckedRange 8 8 :=
  (((mask8.append mask9).append (mask10.append mask11)).append ((mask12.append mask13).append (mask14.append mask15)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart31
