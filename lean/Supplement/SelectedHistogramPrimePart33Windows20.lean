module

public import Supplement.SelectedHistogramPrimePart33Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart33

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice160_0 : BitSieve.Slice trialDivisors layout 160 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_262144 : BitSieve.Slice trialDivisors layout 160 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_524288 : BitSieve.Slice trialDivisors layout 160 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_786432 : BitSieve.Slice trialDivisors layout 160 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_1048576 : BitSieve.Slice trialDivisors layout 160 1048576 10739 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask160 : layout.CheckedRange 160 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1059315) (by decide +kernel) ((slice160_0.append slice160_262144).append (slice160_524288.append (slice160_786432.append slice160_1048576)))

private theorem slice161_0 : BitSieve.Slice trialDivisors layout 161 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_262144 : BitSieve.Slice trialDivisors layout 161 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_524288 : BitSieve.Slice trialDivisors layout 161 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_786432 : BitSieve.Slice trialDivisors layout 161 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_1048576 : BitSieve.Slice trialDivisors layout 161 1048576 11798 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask161 : layout.CheckedRange 161 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1060374) (by decide +kernel) ((slice161_0.append slice161_262144).append (slice161_524288.append (slice161_786432.append slice161_1048576)))

private theorem slice162_0 : BitSieve.Slice trialDivisors layout 162 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_262144 : BitSieve.Slice trialDivisors layout 162 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_524288 : BitSieve.Slice trialDivisors layout 162 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_786432 : BitSieve.Slice trialDivisors layout 162 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_1048576 : BitSieve.Slice trialDivisors layout 162 1048576 12858 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask162 : layout.CheckedRange 162 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1061434) (by decide +kernel) ((slice162_0.append slice162_262144).append (slice162_524288.append (slice162_786432.append slice162_1048576)))

private theorem slice163_0 : BitSieve.Slice trialDivisors layout 163 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_262144 : BitSieve.Slice trialDivisors layout 163 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_524288 : BitSieve.Slice trialDivisors layout 163 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_786432 : BitSieve.Slice trialDivisors layout 163 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_1048576 : BitSieve.Slice trialDivisors layout 163 1048576 13919 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask163 : layout.CheckedRange 163 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1062495) (by decide +kernel) ((slice163_0.append slice163_262144).append (slice163_524288.append (slice163_786432.append slice163_1048576)))

private theorem slice164_0 : BitSieve.Slice trialDivisors layout 164 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_262144 : BitSieve.Slice trialDivisors layout 164 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_524288 : BitSieve.Slice trialDivisors layout 164 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_786432 : BitSieve.Slice trialDivisors layout 164 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_1048576 : BitSieve.Slice trialDivisors layout 164 1048576 14982 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask164 : layout.CheckedRange 164 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1063558) (by decide +kernel) ((slice164_0.append slice164_262144).append (slice164_524288.append (slice164_786432.append slice164_1048576)))

private theorem slice165_0 : BitSieve.Slice trialDivisors layout 165 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_262144 : BitSieve.Slice trialDivisors layout 165 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_524288 : BitSieve.Slice trialDivisors layout 165 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_786432 : BitSieve.Slice trialDivisors layout 165 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_1048576 : BitSieve.Slice trialDivisors layout 165 1048576 16046 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask165 : layout.CheckedRange 165 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1064622) (by decide +kernel) ((slice165_0.append slice165_262144).append (slice165_524288.append (slice165_786432.append slice165_1048576)))

private theorem slice166_0 : BitSieve.Slice trialDivisors layout 166 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_262144 : BitSieve.Slice trialDivisors layout 166 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_524288 : BitSieve.Slice trialDivisors layout 166 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_786432 : BitSieve.Slice trialDivisors layout 166 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_1048576 : BitSieve.Slice trialDivisors layout 166 1048576 17110 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask166 : layout.CheckedRange 166 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1065686) (by decide +kernel) ((slice166_0.append slice166_262144).append (slice166_524288.append (slice166_786432.append slice166_1048576)))

private theorem slice167_0 : BitSieve.Slice trialDivisors layout 167 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_262144 : BitSieve.Slice trialDivisors layout 167 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_524288 : BitSieve.Slice trialDivisors layout 167 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_786432 : BitSieve.Slice trialDivisors layout 167 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_1048576 : BitSieve.Slice trialDivisors layout 167 1048576 18176 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask167 : layout.CheckedRange 167 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1066752) (by decide +kernel) ((slice167_0.append slice167_262144).append (slice167_524288.append (slice167_786432.append slice167_1048576)))

theorem windowRange160 : layout.CheckedRange 160 8 :=
  (((mask160.append mask161).append (mask162.append mask163)).append ((mask164.append mask165).append (mask166.append mask167)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart33
