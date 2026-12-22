module

public import Supplement.SelectedHistogramPrimePart30Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart30

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice168_0 : BitSieve.Slice trialDivisors layout 168 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_262144 : BitSieve.Slice trialDivisors layout 168 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_524288 : BitSieve.Slice trialDivisors layout 168 524288 110717 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask168 : layout.CheckedRange 168 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 635005) (by decide +kernel) (slice168_0.append (slice168_262144.append slice168_524288))

private theorem slice169_0 : BitSieve.Slice trialDivisors layout 169 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_262144 : BitSieve.Slice trialDivisors layout 169 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_524288 : BitSieve.Slice trialDivisors layout 169 524288 111352 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask169 : layout.CheckedRange 169 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 635640) (by decide +kernel) (slice169_0.append (slice169_262144.append slice169_524288))

private theorem slice170_0 : BitSieve.Slice trialDivisors layout 170 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_262144 : BitSieve.Slice trialDivisors layout 170 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_524288 : BitSieve.Slice trialDivisors layout 170 524288 111988 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask170 : layout.CheckedRange 170 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 636276) (by decide +kernel) (slice170_0.append (slice170_262144.append slice170_524288))

private theorem slice171_0 : BitSieve.Slice trialDivisors layout 171 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_262144 : BitSieve.Slice trialDivisors layout 171 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_524288 : BitSieve.Slice trialDivisors layout 171 524288 112624 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask171 : layout.CheckedRange 171 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 636912) (by decide +kernel) (slice171_0.append (slice171_262144.append slice171_524288))

private theorem slice172_0 : BitSieve.Slice trialDivisors layout 172 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_262144 : BitSieve.Slice trialDivisors layout 172 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_524288 : BitSieve.Slice trialDivisors layout 172 524288 113261 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask172 : layout.CheckedRange 172 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 637549) (by decide +kernel) (slice172_0.append (slice172_262144.append slice172_524288))

private theorem slice173_0 : BitSieve.Slice trialDivisors layout 173 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_262144 : BitSieve.Slice trialDivisors layout 173 262144 2295 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask173 : layout.CheckedRange 173 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 264439) (by decide +kernel) (slice173_0.append slice173_262144)

theorem windowRange168 : layout.CheckedRange 168 6 :=
  ((mask168.append (mask169.append mask170)).append (mask171.append (mask172.append mask173)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart30
