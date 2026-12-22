module

public import Supplement.SelectedHistogramPrimePart34Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart34

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice104_0 : BitSieve.Slice trialDivisors layout 104 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_262144 : BitSieve.Slice trialDivisors layout 104 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_524288 : BitSieve.Slice trialDivisors layout 104 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_786432 : BitSieve.Slice trialDivisors layout 104 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_1048576 : BitSieve.Slice trialDivisors layout 104 1048576 142150 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask104 : layout.CheckedRange 104 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1190726) (by decide +kernel) ((slice104_0.append slice104_262144).append (slice104_524288.append (slice104_786432.append slice104_1048576)))

private theorem slice105_0 : BitSieve.Slice trialDivisors layout 105 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_262144 : BitSieve.Slice trialDivisors layout 105 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_524288 : BitSieve.Slice trialDivisors layout 105 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_786432 : BitSieve.Slice trialDivisors layout 105 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_1048576 : BitSieve.Slice trialDivisors layout 105 1048576 143341 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask105 : layout.CheckedRange 105 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1191917) (by decide +kernel) ((slice105_0.append slice105_262144).append (slice105_524288.append (slice105_786432.append slice105_1048576)))

private theorem slice106_0 : BitSieve.Slice trialDivisors layout 106 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_262144 : BitSieve.Slice trialDivisors layout 106 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_524288 : BitSieve.Slice trialDivisors layout 106 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_786432 : BitSieve.Slice trialDivisors layout 106 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_1048576 : BitSieve.Slice trialDivisors layout 106 1048576 144533 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask106 : layout.CheckedRange 106 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1193109) (by decide +kernel) ((slice106_0.append slice106_262144).append (slice106_524288.append (slice106_786432.append slice106_1048576)))

private theorem slice107_0 : BitSieve.Slice trialDivisors layout 107 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_262144 : BitSieve.Slice trialDivisors layout 107 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_524288 : BitSieve.Slice trialDivisors layout 107 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_786432 : BitSieve.Slice trialDivisors layout 107 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_1048576 : BitSieve.Slice trialDivisors layout 107 1048576 145726 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask107 : layout.CheckedRange 107 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1194302) (by decide +kernel) ((slice107_0.append slice107_262144).append (slice107_524288.append (slice107_786432.append slice107_1048576)))

private theorem slice108_0 : BitSieve.Slice trialDivisors layout 108 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_262144 : BitSieve.Slice trialDivisors layout 108 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_524288 : BitSieve.Slice trialDivisors layout 108 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_786432 : BitSieve.Slice trialDivisors layout 108 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_1048576 : BitSieve.Slice trialDivisors layout 108 1048576 146921 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask108 : layout.CheckedRange 108 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1195497) (by decide +kernel) ((slice108_0.append slice108_262144).append (slice108_524288.append (slice108_786432.append slice108_1048576)))

private theorem slice109_0 : BitSieve.Slice trialDivisors layout 109 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_262144 : BitSieve.Slice trialDivisors layout 109 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_524288 : BitSieve.Slice trialDivisors layout 109 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_786432 : BitSieve.Slice trialDivisors layout 109 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_1048576 : BitSieve.Slice trialDivisors layout 109 1048576 148116 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask109 : layout.CheckedRange 109 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1196692) (by decide +kernel) ((slice109_0.append slice109_262144).append (slice109_524288.append (slice109_786432.append slice109_1048576)))

private theorem slice110_0 : BitSieve.Slice trialDivisors layout 110 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_262144 : BitSieve.Slice trialDivisors layout 110 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_524288 : BitSieve.Slice trialDivisors layout 110 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_786432 : BitSieve.Slice trialDivisors layout 110 786432 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_1048576 : BitSieve.Slice trialDivisors layout 110 1048576 149312 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask110 : layout.CheckedRange 110 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 1197888) (by decide +kernel) ((slice110_0.append slice110_262144).append (slice110_524288.append (slice110_786432.append slice110_1048576)))

private theorem slice111_0 : BitSieve.Slice trialDivisors layout 111 0 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_262144 : BitSieve.Slice trialDivisors layout 111 262144 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_524288 : BitSieve.Slice trialDivisors layout 111 524288 262144 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_786432 : BitSieve.Slice trialDivisors layout 111 786432 168029 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask111 : layout.CheckedRange 111 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 954461) (by decide +kernel) ((slice111_0.append slice111_262144).append (slice111_524288.append slice111_786432))

theorem windowRange104 : layout.CheckedRange 104 8 :=
  (((mask104.append mask105).append (mask106.append mask107)).append ((mask108.append mask109).append (mask110.append mask111)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart34
