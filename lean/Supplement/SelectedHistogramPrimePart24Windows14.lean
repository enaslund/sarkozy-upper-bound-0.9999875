module

public import Supplement.SelectedHistogramPrimePart24Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart24

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice112_0 : BitSieve.Slice trialDivisors layout 112 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_16384 : BitSieve.Slice trialDivisors layout 112 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_32768 : BitSieve.Slice trialDivisors layout 112 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_49152 : BitSieve.Slice trialDivisors layout 112 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_65536 : BitSieve.Slice trialDivisors layout 112 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_81920 : BitSieve.Slice trialDivisors layout 112 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_98304 : BitSieve.Slice trialDivisors layout 112 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_114688 : BitSieve.Slice trialDivisors layout 112 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_131072 : BitSieve.Slice trialDivisors layout 112 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_147456 : BitSieve.Slice trialDivisors layout 112 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_163840 : BitSieve.Slice trialDivisors layout 112 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_180224 : BitSieve.Slice trialDivisors layout 112 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_196608 : BitSieve.Slice trialDivisors layout 112 196608 15518 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask112 : layout.CheckedRange 112 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 212126) (by decide +kernel) (((slice112_0.append (slice112_16384.append slice112_32768)).append (slice112_49152.append (slice112_65536.append slice112_81920))).append ((slice112_98304.append (slice112_114688.append slice112_131072)).append ((slice112_147456.append slice112_163840).append (slice112_180224.append slice112_196608))))

private theorem slice113_0 : BitSieve.Slice trialDivisors layout 113 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_16384 : BitSieve.Slice trialDivisors layout 113 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_32768 : BitSieve.Slice trialDivisors layout 113 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_49152 : BitSieve.Slice trialDivisors layout 113 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_65536 : BitSieve.Slice trialDivisors layout 113 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_81920 : BitSieve.Slice trialDivisors layout 113 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_98304 : BitSieve.Slice trialDivisors layout 113 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_114688 : BitSieve.Slice trialDivisors layout 113 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_131072 : BitSieve.Slice trialDivisors layout 113 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_147456 : BitSieve.Slice trialDivisors layout 113 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_163840 : BitSieve.Slice trialDivisors layout 113 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_180224 : BitSieve.Slice trialDivisors layout 113 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_196608 : BitSieve.Slice trialDivisors layout 113 196608 15731 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask113 : layout.CheckedRange 113 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 212339) (by decide +kernel) (((slice113_0.append (slice113_16384.append slice113_32768)).append (slice113_49152.append (slice113_65536.append slice113_81920))).append ((slice113_98304.append (slice113_114688.append slice113_131072)).append ((slice113_147456.append slice113_163840).append (slice113_180224.append slice113_196608))))

private theorem slice114_0 : BitSieve.Slice trialDivisors layout 114 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_16384 : BitSieve.Slice trialDivisors layout 114 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_32768 : BitSieve.Slice trialDivisors layout 114 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_49152 : BitSieve.Slice trialDivisors layout 114 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_65536 : BitSieve.Slice trialDivisors layout 114 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_81920 : BitSieve.Slice trialDivisors layout 114 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_98304 : BitSieve.Slice trialDivisors layout 114 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_114688 : BitSieve.Slice trialDivisors layout 114 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_131072 : BitSieve.Slice trialDivisors layout 114 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_147456 : BitSieve.Slice trialDivisors layout 114 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_163840 : BitSieve.Slice trialDivisors layout 114 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_180224 : BitSieve.Slice trialDivisors layout 114 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_196608 : BitSieve.Slice trialDivisors layout 114 196608 15942 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask114 : layout.CheckedRange 114 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 212550) (by decide +kernel) (((slice114_0.append (slice114_16384.append slice114_32768)).append (slice114_49152.append (slice114_65536.append slice114_81920))).append ((slice114_98304.append (slice114_114688.append slice114_131072)).append ((slice114_147456.append slice114_163840).append (slice114_180224.append slice114_196608))))

private theorem slice115_0 : BitSieve.Slice trialDivisors layout 115 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_16384 : BitSieve.Slice trialDivisors layout 115 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_32768 : BitSieve.Slice trialDivisors layout 115 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_49152 : BitSieve.Slice trialDivisors layout 115 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_65536 : BitSieve.Slice trialDivisors layout 115 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_81920 : BitSieve.Slice trialDivisors layout 115 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_98304 : BitSieve.Slice trialDivisors layout 115 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_114688 : BitSieve.Slice trialDivisors layout 115 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_131072 : BitSieve.Slice trialDivisors layout 115 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_147456 : BitSieve.Slice trialDivisors layout 115 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_163840 : BitSieve.Slice trialDivisors layout 115 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_180224 : BitSieve.Slice trialDivisors layout 115 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_196608 : BitSieve.Slice trialDivisors layout 115 196608 16155 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask115 : layout.CheckedRange 115 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 212763) (by decide +kernel) (((slice115_0.append (slice115_16384.append slice115_32768)).append (slice115_49152.append (slice115_65536.append slice115_81920))).append ((slice115_98304.append (slice115_114688.append slice115_131072)).append ((slice115_147456.append slice115_163840).append (slice115_180224.append slice115_196608))))

private theorem slice116_0 : BitSieve.Slice trialDivisors layout 116 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_16384 : BitSieve.Slice trialDivisors layout 116 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_32768 : BitSieve.Slice trialDivisors layout 116 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_49152 : BitSieve.Slice trialDivisors layout 116 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_65536 : BitSieve.Slice trialDivisors layout 116 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_81920 : BitSieve.Slice trialDivisors layout 116 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_98304 : BitSieve.Slice trialDivisors layout 116 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_114688 : BitSieve.Slice trialDivisors layout 116 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_131072 : BitSieve.Slice trialDivisors layout 116 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_147456 : BitSieve.Slice trialDivisors layout 116 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_163840 : BitSieve.Slice trialDivisors layout 116 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_180224 : BitSieve.Slice trialDivisors layout 116 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_196608 : BitSieve.Slice trialDivisors layout 116 196608 16368 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask116 : layout.CheckedRange 116 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 212976) (by decide +kernel) (((slice116_0.append (slice116_16384.append slice116_32768)).append (slice116_49152.append (slice116_65536.append slice116_81920))).append ((slice116_98304.append (slice116_114688.append slice116_131072)).append ((slice116_147456.append slice116_163840).append (slice116_180224.append slice116_196608))))

private theorem slice117_0 : BitSieve.Slice trialDivisors layout 117 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_16384 : BitSieve.Slice trialDivisors layout 117 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_32768 : BitSieve.Slice trialDivisors layout 117 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_49152 : BitSieve.Slice trialDivisors layout 117 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_65536 : BitSieve.Slice trialDivisors layout 117 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_81920 : BitSieve.Slice trialDivisors layout 117 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_98304 : BitSieve.Slice trialDivisors layout 117 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_114688 : BitSieve.Slice trialDivisors layout 117 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_131072 : BitSieve.Slice trialDivisors layout 117 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_147456 : BitSieve.Slice trialDivisors layout 117 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_163840 : BitSieve.Slice trialDivisors layout 117 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_180224 : BitSieve.Slice trialDivisors layout 117 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_196608 : BitSieve.Slice trialDivisors layout 117 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_212992 : BitSieve.Slice trialDivisors layout 117 212992 197 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask117 : layout.CheckedRange 117 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 213189) (by decide +kernel) (((slice117_0.append (slice117_16384.append slice117_32768)).append ((slice117_49152.append slice117_65536).append (slice117_81920.append slice117_98304))).append ((slice117_114688.append (slice117_131072.append slice117_147456)).append ((slice117_163840.append slice117_180224).append (slice117_196608.append slice117_212992))))

private theorem slice118_0 : BitSieve.Slice trialDivisors layout 118 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_16384 : BitSieve.Slice trialDivisors layout 118 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_32768 : BitSieve.Slice trialDivisors layout 118 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_49152 : BitSieve.Slice trialDivisors layout 118 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_65536 : BitSieve.Slice trialDivisors layout 118 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_81920 : BitSieve.Slice trialDivisors layout 118 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_98304 : BitSieve.Slice trialDivisors layout 118 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_114688 : BitSieve.Slice trialDivisors layout 118 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_131072 : BitSieve.Slice trialDivisors layout 118 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_147456 : BitSieve.Slice trialDivisors layout 118 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_163840 : BitSieve.Slice trialDivisors layout 118 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_180224 : BitSieve.Slice trialDivisors layout 118 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_196608 : BitSieve.Slice trialDivisors layout 118 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_212992 : BitSieve.Slice trialDivisors layout 118 212992 410 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask118 : layout.CheckedRange 118 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 213402) (by decide +kernel) (((slice118_0.append (slice118_16384.append slice118_32768)).append ((slice118_49152.append slice118_65536).append (slice118_81920.append slice118_98304))).append ((slice118_114688.append (slice118_131072.append slice118_147456)).append ((slice118_163840.append slice118_180224).append (slice118_196608.append slice118_212992))))

private theorem slice119_0 : BitSieve.Slice trialDivisors layout 119 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_16384 : BitSieve.Slice trialDivisors layout 119 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_32768 : BitSieve.Slice trialDivisors layout 119 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_49152 : BitSieve.Slice trialDivisors layout 119 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_65536 : BitSieve.Slice trialDivisors layout 119 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_81920 : BitSieve.Slice trialDivisors layout 119 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_98304 : BitSieve.Slice trialDivisors layout 119 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_114688 : BitSieve.Slice trialDivisors layout 119 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_131072 : BitSieve.Slice trialDivisors layout 119 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_147456 : BitSieve.Slice trialDivisors layout 119 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_163840 : BitSieve.Slice trialDivisors layout 119 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_180224 : BitSieve.Slice trialDivisors layout 119 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_196608 : BitSieve.Slice trialDivisors layout 119 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_212992 : BitSieve.Slice trialDivisors layout 119 212992 624 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask119 : layout.CheckedRange 119 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 213616) (by decide +kernel) (((slice119_0.append (slice119_16384.append slice119_32768)).append ((slice119_49152.append slice119_65536).append (slice119_81920.append slice119_98304))).append ((slice119_114688.append (slice119_131072.append slice119_147456)).append ((slice119_163840.append slice119_180224).append (slice119_196608.append slice119_212992))))

theorem windowRange112 : layout.CheckedRange 112 8 :=
  (((mask112.append mask113).append (mask114.append mask115)).append ((mask116.append mask117).append (mask118.append mask119)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart24
