module

public import Supplement.SelectedHistogramPrimePart31Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart31

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice16_0 : BitSieve.Slice trialDivisors layout 16 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_262144 : BitSieve.Slice trialDivisors layout 16 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_524288 : BitSieve.Slice trialDivisors layout 16 524288 124187 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask16 : layout.CheckedRange 16 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 648475) (by decide +kernel) (slice16_0.append (slice16_262144.append slice16_524288))

private theorem slice17_0 : BitSieve.Slice trialDivisors layout 17 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_262144 : BitSieve.Slice trialDivisors layout 17 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_524288 : BitSieve.Slice trialDivisors layout 17 524288 124835 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask17 : layout.CheckedRange 17 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 649123) (by decide +kernel) (slice17_0.append (slice17_262144.append slice17_524288))

private theorem slice18_0 : BitSieve.Slice trialDivisors layout 18 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_262144 : BitSieve.Slice trialDivisors layout 18 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_524288 : BitSieve.Slice trialDivisors layout 18 524288 125484 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask18 : layout.CheckedRange 18 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 649772) (by decide +kernel) (slice18_0.append (slice18_262144.append slice18_524288))

private theorem slice19_0 : BitSieve.Slice trialDivisors layout 19 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_262144 : BitSieve.Slice trialDivisors layout 19 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_524288 : BitSieve.Slice trialDivisors layout 19 524288 126134 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask19 : layout.CheckedRange 19 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 650422) (by decide +kernel) (slice19_0.append (slice19_262144.append slice19_524288))

private theorem slice20_0 : BitSieve.Slice trialDivisors layout 20 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_262144 : BitSieve.Slice trialDivisors layout 20 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_524288 : BitSieve.Slice trialDivisors layout 20 524288 126784 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask20 : layout.CheckedRange 20 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 651072) (by decide +kernel) (slice20_0.append (slice20_262144.append slice20_524288))

private theorem slice21_0 : BitSieve.Slice trialDivisors layout 21 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_262144 : BitSieve.Slice trialDivisors layout 21 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_524288 : BitSieve.Slice trialDivisors layout 21 524288 127435 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask21 : layout.CheckedRange 21 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 651723) (by decide +kernel) (slice21_0.append (slice21_262144.append slice21_524288))

private theorem slice22_0 : BitSieve.Slice trialDivisors layout 22 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_262144 : BitSieve.Slice trialDivisors layout 22 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_524288 : BitSieve.Slice trialDivisors layout 22 524288 128087 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask22 : layout.CheckedRange 22 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 652375) (by decide +kernel) (slice22_0.append (slice22_262144.append slice22_524288))

private theorem slice23_0 : BitSieve.Slice trialDivisors layout 23 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_262144 : BitSieve.Slice trialDivisors layout 23 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_524288 : BitSieve.Slice trialDivisors layout 23 524288 128740 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask23 : layout.CheckedRange 23 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 653028) (by decide +kernel) (slice23_0.append (slice23_262144.append slice23_524288))

theorem windowRange16 : layout.CheckedRange 16 8 :=
  (((mask16.append mask17).append (mask18.append mask19)).append ((mask20.append mask21).append (mask22.append mask23)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart31
