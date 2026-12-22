module

public import Supplement.SelectedHistogramPrimePart31Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart31

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice128_0 : BitSieve.Slice trialDivisors layout 128 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_262144 : BitSieve.Slice trialDivisors layout 128 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_524288 : BitSieve.Slice trialDivisors layout 128 524288 200999 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask128 : layout.CheckedRange 128 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 725287) (by decide +kernel) (slice128_0.append (slice128_262144.append slice128_524288))

private theorem slice129_0 : BitSieve.Slice trialDivisors layout 129 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_262144 : BitSieve.Slice trialDivisors layout 129 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_524288 : BitSieve.Slice trialDivisors layout 129 524288 201723 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask129 : layout.CheckedRange 129 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 726011) (by decide +kernel) (slice129_0.append (slice129_262144.append slice129_524288))

private theorem slice130_0 : BitSieve.Slice trialDivisors layout 130 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_262144 : BitSieve.Slice trialDivisors layout 130 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_524288 : BitSieve.Slice trialDivisors layout 130 524288 202450 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask130 : layout.CheckedRange 130 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 726738) (by decide +kernel) (slice130_0.append (slice130_262144.append slice130_524288))

private theorem slice131_0 : BitSieve.Slice trialDivisors layout 131 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_262144 : BitSieve.Slice trialDivisors layout 131 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_524288 : BitSieve.Slice trialDivisors layout 131 524288 203176 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask131 : layout.CheckedRange 131 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 727464) (by decide +kernel) (slice131_0.append (slice131_262144.append slice131_524288))

private theorem slice132_0 : BitSieve.Slice trialDivisors layout 132 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_262144 : BitSieve.Slice trialDivisors layout 132 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_524288 : BitSieve.Slice trialDivisors layout 132 524288 203904 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask132 : layout.CheckedRange 132 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 728192) (by decide +kernel) (slice132_0.append (slice132_262144.append slice132_524288))

private theorem slice133_0 : BitSieve.Slice trialDivisors layout 133 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_262144 : BitSieve.Slice trialDivisors layout 133 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_524288 : BitSieve.Slice trialDivisors layout 133 524288 204632 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask133 : layout.CheckedRange 133 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 728920) (by decide +kernel) (slice133_0.append (slice133_262144.append slice133_524288))

private theorem slice134_0 : BitSieve.Slice trialDivisors layout 134 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_262144 : BitSieve.Slice trialDivisors layout 134 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_524288 : BitSieve.Slice trialDivisors layout 134 524288 205361 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask134 : layout.CheckedRange 134 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 729649) (by decide +kernel) (slice134_0.append (slice134_262144.append slice134_524288))

private theorem slice135_0 : BitSieve.Slice trialDivisors layout 135 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_262144 : BitSieve.Slice trialDivisors layout 135 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_524288 : BitSieve.Slice trialDivisors layout 135 524288 206091 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask135 : layout.CheckedRange 135 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 730379) (by decide +kernel) (slice135_0.append (slice135_262144.append slice135_524288))

theorem windowRange128 : layout.CheckedRange 128 8 :=
  (((mask128.append mask129).append (mask130.append mask131)).append ((mask132.append mask133).append (mask134.append mask135)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart31
