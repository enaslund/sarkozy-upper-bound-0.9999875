module

public import Supplement.SelectedHistogramPrimePart33Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart33

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice144_0 : BitSieve.Slice trialDivisors layout 144 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_262144 : BitSieve.Slice trialDivisors layout 144 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_524288 : BitSieve.Slice trialDivisors layout 144 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_786432 : BitSieve.Slice trialDivisors layout 144 786432 256076 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask144 : layout.CheckedRange 144 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1042508) (by decide +kernel) ((slice144_0.append slice144_262144).append (slice144_524288.append slice144_786432))

private theorem slice145_0 : BitSieve.Slice trialDivisors layout 145 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_262144 : BitSieve.Slice trialDivisors layout 145 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_524288 : BitSieve.Slice trialDivisors layout 145 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_786432 : BitSieve.Slice trialDivisors layout 145 786432 257119 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask145 : layout.CheckedRange 145 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1043551) (by decide +kernel) ((slice145_0.append slice145_262144).append (slice145_524288.append slice145_786432))

private theorem slice146_0 : BitSieve.Slice trialDivisors layout 146 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_262144 : BitSieve.Slice trialDivisors layout 146 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_524288 : BitSieve.Slice trialDivisors layout 146 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_786432 : BitSieve.Slice trialDivisors layout 146 786432 258163 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask146 : layout.CheckedRange 146 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1044595) (by decide +kernel) ((slice146_0.append slice146_262144).append (slice146_524288.append slice146_786432))

private theorem slice147_0 : BitSieve.Slice trialDivisors layout 147 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_262144 : BitSieve.Slice trialDivisors layout 147 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_524288 : BitSieve.Slice trialDivisors layout 147 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_786432 : BitSieve.Slice trialDivisors layout 147 786432 259207 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask147 : layout.CheckedRange 147 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1045639) (by decide +kernel) ((slice147_0.append slice147_262144).append (slice147_524288.append slice147_786432))

private theorem slice148_0 : BitSieve.Slice trialDivisors layout 148 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_262144 : BitSieve.Slice trialDivisors layout 148 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_524288 : BitSieve.Slice trialDivisors layout 148 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_786432 : BitSieve.Slice trialDivisors layout 148 786432 260253 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask148 : layout.CheckedRange 148 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1046685) (by decide +kernel) ((slice148_0.append slice148_262144).append (slice148_524288.append slice148_786432))

private theorem slice149_0 : BitSieve.Slice trialDivisors layout 149 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_262144 : BitSieve.Slice trialDivisors layout 149 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_524288 : BitSieve.Slice trialDivisors layout 149 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_786432 : BitSieve.Slice trialDivisors layout 149 786432 261300 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask149 : layout.CheckedRange 149 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1047732) (by decide +kernel) ((slice149_0.append slice149_262144).append (slice149_524288.append slice149_786432))

private theorem slice150_0 : BitSieve.Slice trialDivisors layout 150 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_262144 : BitSieve.Slice trialDivisors layout 150 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_524288 : BitSieve.Slice trialDivisors layout 150 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_786432 : BitSieve.Slice trialDivisors layout 150 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_1048576 : BitSieve.Slice trialDivisors layout 150 1048576 203 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask150 : layout.CheckedRange 150 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1048779) (by decide +kernel) ((slice150_0.append slice150_262144).append (slice150_524288.append (slice150_786432.append slice150_1048576)))

private theorem slice151_0 : BitSieve.Slice trialDivisors layout 151 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_262144 : BitSieve.Slice trialDivisors layout 151 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_524288 : BitSieve.Slice trialDivisors layout 151 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_786432 : BitSieve.Slice trialDivisors layout 151 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_1048576 : BitSieve.Slice trialDivisors layout 151 1048576 1252 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask151 : layout.CheckedRange 151 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1049828) (by decide +kernel) ((slice151_0.append slice151_262144).append (slice151_524288.append (slice151_786432.append slice151_1048576)))

theorem windowRange144 : layout.CheckedRange 144 8 :=
  (((mask144.append mask145).append (mask146.append mask147)).append ((mask148.append mask149).append (mask150.append mask151)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart33
