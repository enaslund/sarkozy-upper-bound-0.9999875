module

public import Supplement.SelectedHistogramPrimePart29Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart29

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice40_0 : BitSieve.Slice trialDivisors layout 40 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_16384 : BitSieve.Slice trialDivisors layout 40 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_32768 : BitSieve.Slice trialDivisors layout 40 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_49152 : BitSieve.Slice trialDivisors layout 40 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_65536 : BitSieve.Slice trialDivisors layout 40 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_81920 : BitSieve.Slice trialDivisors layout 40 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_98304 : BitSieve.Slice trialDivisors layout 40 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_114688 : BitSieve.Slice trialDivisors layout 40 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_131072 : BitSieve.Slice trialDivisors layout 40 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_147456 : BitSieve.Slice trialDivisors layout 40 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_163840 : BitSieve.Slice trialDivisors layout 40 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_180224 : BitSieve.Slice trialDivisors layout 40 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_196608 : BitSieve.Slice trialDivisors layout 40 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_212992 : BitSieve.Slice trialDivisors layout 40 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_229376 : BitSieve.Slice trialDivisors layout 40 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_245760 : BitSieve.Slice trialDivisors layout 40 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_262144 : BitSieve.Slice trialDivisors layout 40 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_278528 : BitSieve.Slice trialDivisors layout 40 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_294912 : BitSieve.Slice trialDivisors layout 40 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_311296 : BitSieve.Slice trialDivisors layout 40 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_327680 : BitSieve.Slice trialDivisors layout 40 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_344064 : BitSieve.Slice trialDivisors layout 40 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_360448 : BitSieve.Slice trialDivisors layout 40 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_376832 : BitSieve.Slice trialDivisors layout 40 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_393216 : BitSieve.Slice trialDivisors layout 40 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_409600 : BitSieve.Slice trialDivisors layout 40 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_425984 : BitSieve.Slice trialDivisors layout 40 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_442368 : BitSieve.Slice trialDivisors layout 40 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice40_458752 : BitSieve.Slice trialDivisors layout 40 458752 10803 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask40 : layout.CheckedRange 40 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 469555) (by decide +kernel) ((((slice40_0.append (slice40_16384.append slice40_32768)).append ((slice40_49152.append slice40_65536).append (slice40_81920.append slice40_98304))).append ((slice40_114688.append (slice40_131072.append slice40_147456)).append ((slice40_163840.append slice40_180224).append (slice40_196608.append slice40_212992)))).append (((slice40_229376.append (slice40_245760.append slice40_262144)).append ((slice40_278528.append slice40_294912).append (slice40_311296.append slice40_327680))).append (((slice40_344064.append slice40_360448).append (slice40_376832.append slice40_393216)).append ((slice40_409600.append slice40_425984).append (slice40_442368.append slice40_458752)))))

private theorem slice41_0 : BitSieve.Slice trialDivisors layout 41 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_16384 : BitSieve.Slice trialDivisors layout 41 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_32768 : BitSieve.Slice trialDivisors layout 41 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_49152 : BitSieve.Slice trialDivisors layout 41 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_65536 : BitSieve.Slice trialDivisors layout 41 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_81920 : BitSieve.Slice trialDivisors layout 41 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_98304 : BitSieve.Slice trialDivisors layout 41 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_114688 : BitSieve.Slice trialDivisors layout 41 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_131072 : BitSieve.Slice trialDivisors layout 41 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_147456 : BitSieve.Slice trialDivisors layout 41 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_163840 : BitSieve.Slice trialDivisors layout 41 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_180224 : BitSieve.Slice trialDivisors layout 41 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_196608 : BitSieve.Slice trialDivisors layout 41 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_212992 : BitSieve.Slice trialDivisors layout 41 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_229376 : BitSieve.Slice trialDivisors layout 41 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_245760 : BitSieve.Slice trialDivisors layout 41 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_262144 : BitSieve.Slice trialDivisors layout 41 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_278528 : BitSieve.Slice trialDivisors layout 41 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_294912 : BitSieve.Slice trialDivisors layout 41 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_311296 : BitSieve.Slice trialDivisors layout 41 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_327680 : BitSieve.Slice trialDivisors layout 41 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_344064 : BitSieve.Slice trialDivisors layout 41 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_360448 : BitSieve.Slice trialDivisors layout 41 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_376832 : BitSieve.Slice trialDivisors layout 41 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_393216 : BitSieve.Slice trialDivisors layout 41 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_409600 : BitSieve.Slice trialDivisors layout 41 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_425984 : BitSieve.Slice trialDivisors layout 41 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_442368 : BitSieve.Slice trialDivisors layout 41 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice41_458752 : BitSieve.Slice trialDivisors layout 41 458752 11272 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask41 : layout.CheckedRange 41 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 470024) (by decide +kernel) ((((slice41_0.append (slice41_16384.append slice41_32768)).append ((slice41_49152.append slice41_65536).append (slice41_81920.append slice41_98304))).append ((slice41_114688.append (slice41_131072.append slice41_147456)).append ((slice41_163840.append slice41_180224).append (slice41_196608.append slice41_212992)))).append (((slice41_229376.append (slice41_245760.append slice41_262144)).append ((slice41_278528.append slice41_294912).append (slice41_311296.append slice41_327680))).append (((slice41_344064.append slice41_360448).append (slice41_376832.append slice41_393216)).append ((slice41_409600.append slice41_425984).append (slice41_442368.append slice41_458752)))))

private theorem slice42_0 : BitSieve.Slice trialDivisors layout 42 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_16384 : BitSieve.Slice trialDivisors layout 42 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_32768 : BitSieve.Slice trialDivisors layout 42 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_49152 : BitSieve.Slice trialDivisors layout 42 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_65536 : BitSieve.Slice trialDivisors layout 42 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_81920 : BitSieve.Slice trialDivisors layout 42 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_98304 : BitSieve.Slice trialDivisors layout 42 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_114688 : BitSieve.Slice trialDivisors layout 42 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_131072 : BitSieve.Slice trialDivisors layout 42 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_147456 : BitSieve.Slice trialDivisors layout 42 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_163840 : BitSieve.Slice trialDivisors layout 42 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_180224 : BitSieve.Slice trialDivisors layout 42 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_196608 : BitSieve.Slice trialDivisors layout 42 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_212992 : BitSieve.Slice trialDivisors layout 42 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_229376 : BitSieve.Slice trialDivisors layout 42 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_245760 : BitSieve.Slice trialDivisors layout 42 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_262144 : BitSieve.Slice trialDivisors layout 42 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_278528 : BitSieve.Slice trialDivisors layout 42 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_294912 : BitSieve.Slice trialDivisors layout 42 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_311296 : BitSieve.Slice trialDivisors layout 42 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_327680 : BitSieve.Slice trialDivisors layout 42 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_344064 : BitSieve.Slice trialDivisors layout 42 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_360448 : BitSieve.Slice trialDivisors layout 42 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_376832 : BitSieve.Slice trialDivisors layout 42 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_393216 : BitSieve.Slice trialDivisors layout 42 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_409600 : BitSieve.Slice trialDivisors layout 42 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_425984 : BitSieve.Slice trialDivisors layout 42 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_442368 : BitSieve.Slice trialDivisors layout 42 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice42_458752 : BitSieve.Slice trialDivisors layout 42 458752 11742 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask42 : layout.CheckedRange 42 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 470494) (by decide +kernel) ((((slice42_0.append (slice42_16384.append slice42_32768)).append ((slice42_49152.append slice42_65536).append (slice42_81920.append slice42_98304))).append ((slice42_114688.append (slice42_131072.append slice42_147456)).append ((slice42_163840.append slice42_180224).append (slice42_196608.append slice42_212992)))).append (((slice42_229376.append (slice42_245760.append slice42_262144)).append ((slice42_278528.append slice42_294912).append (slice42_311296.append slice42_327680))).append (((slice42_344064.append slice42_360448).append (slice42_376832.append slice42_393216)).append ((slice42_409600.append slice42_425984).append (slice42_442368.append slice42_458752)))))

private theorem slice43_0 : BitSieve.Slice trialDivisors layout 43 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_16384 : BitSieve.Slice trialDivisors layout 43 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_32768 : BitSieve.Slice trialDivisors layout 43 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_49152 : BitSieve.Slice trialDivisors layout 43 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_65536 : BitSieve.Slice trialDivisors layout 43 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_81920 : BitSieve.Slice trialDivisors layout 43 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_98304 : BitSieve.Slice trialDivisors layout 43 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_114688 : BitSieve.Slice trialDivisors layout 43 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_131072 : BitSieve.Slice trialDivisors layout 43 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_147456 : BitSieve.Slice trialDivisors layout 43 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_163840 : BitSieve.Slice trialDivisors layout 43 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_180224 : BitSieve.Slice trialDivisors layout 43 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_196608 : BitSieve.Slice trialDivisors layout 43 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_212992 : BitSieve.Slice trialDivisors layout 43 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_229376 : BitSieve.Slice trialDivisors layout 43 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_245760 : BitSieve.Slice trialDivisors layout 43 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_262144 : BitSieve.Slice trialDivisors layout 43 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_278528 : BitSieve.Slice trialDivisors layout 43 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_294912 : BitSieve.Slice trialDivisors layout 43 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_311296 : BitSieve.Slice trialDivisors layout 43 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_327680 : BitSieve.Slice trialDivisors layout 43 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_344064 : BitSieve.Slice trialDivisors layout 43 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_360448 : BitSieve.Slice trialDivisors layout 43 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_376832 : BitSieve.Slice trialDivisors layout 43 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_393216 : BitSieve.Slice trialDivisors layout 43 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_409600 : BitSieve.Slice trialDivisors layout 43 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_425984 : BitSieve.Slice trialDivisors layout 43 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_442368 : BitSieve.Slice trialDivisors layout 43 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice43_458752 : BitSieve.Slice trialDivisors layout 43 458752 12212 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask43 : layout.CheckedRange 43 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 470964) (by decide +kernel) ((((slice43_0.append (slice43_16384.append slice43_32768)).append ((slice43_49152.append slice43_65536).append (slice43_81920.append slice43_98304))).append ((slice43_114688.append (slice43_131072.append slice43_147456)).append ((slice43_163840.append slice43_180224).append (slice43_196608.append slice43_212992)))).append (((slice43_229376.append (slice43_245760.append slice43_262144)).append ((slice43_278528.append slice43_294912).append (slice43_311296.append slice43_327680))).append (((slice43_344064.append slice43_360448).append (slice43_376832.append slice43_393216)).append ((slice43_409600.append slice43_425984).append (slice43_442368.append slice43_458752)))))

private theorem slice44_0 : BitSieve.Slice trialDivisors layout 44 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_16384 : BitSieve.Slice trialDivisors layout 44 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_32768 : BitSieve.Slice trialDivisors layout 44 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_49152 : BitSieve.Slice trialDivisors layout 44 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_65536 : BitSieve.Slice trialDivisors layout 44 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_81920 : BitSieve.Slice trialDivisors layout 44 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_98304 : BitSieve.Slice trialDivisors layout 44 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_114688 : BitSieve.Slice trialDivisors layout 44 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_131072 : BitSieve.Slice trialDivisors layout 44 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_147456 : BitSieve.Slice trialDivisors layout 44 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_163840 : BitSieve.Slice trialDivisors layout 44 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_180224 : BitSieve.Slice trialDivisors layout 44 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_196608 : BitSieve.Slice trialDivisors layout 44 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_212992 : BitSieve.Slice trialDivisors layout 44 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_229376 : BitSieve.Slice trialDivisors layout 44 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_245760 : BitSieve.Slice trialDivisors layout 44 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_262144 : BitSieve.Slice trialDivisors layout 44 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_278528 : BitSieve.Slice trialDivisors layout 44 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_294912 : BitSieve.Slice trialDivisors layout 44 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_311296 : BitSieve.Slice trialDivisors layout 44 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_327680 : BitSieve.Slice trialDivisors layout 44 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_344064 : BitSieve.Slice trialDivisors layout 44 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_360448 : BitSieve.Slice trialDivisors layout 44 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_376832 : BitSieve.Slice trialDivisors layout 44 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_393216 : BitSieve.Slice trialDivisors layout 44 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_409600 : BitSieve.Slice trialDivisors layout 44 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_425984 : BitSieve.Slice trialDivisors layout 44 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_442368 : BitSieve.Slice trialDivisors layout 44 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice44_458752 : BitSieve.Slice trialDivisors layout 44 458752 12684 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask44 : layout.CheckedRange 44 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 471436) (by decide +kernel) ((((slice44_0.append (slice44_16384.append slice44_32768)).append ((slice44_49152.append slice44_65536).append (slice44_81920.append slice44_98304))).append ((slice44_114688.append (slice44_131072.append slice44_147456)).append ((slice44_163840.append slice44_180224).append (slice44_196608.append slice44_212992)))).append (((slice44_229376.append (slice44_245760.append slice44_262144)).append ((slice44_278528.append slice44_294912).append (slice44_311296.append slice44_327680))).append (((slice44_344064.append slice44_360448).append (slice44_376832.append slice44_393216)).append ((slice44_409600.append slice44_425984).append (slice44_442368.append slice44_458752)))))

private theorem slice45_0 : BitSieve.Slice trialDivisors layout 45 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_16384 : BitSieve.Slice trialDivisors layout 45 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_32768 : BitSieve.Slice trialDivisors layout 45 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_49152 : BitSieve.Slice trialDivisors layout 45 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_65536 : BitSieve.Slice trialDivisors layout 45 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_81920 : BitSieve.Slice trialDivisors layout 45 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_98304 : BitSieve.Slice trialDivisors layout 45 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_114688 : BitSieve.Slice trialDivisors layout 45 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_131072 : BitSieve.Slice trialDivisors layout 45 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_147456 : BitSieve.Slice trialDivisors layout 45 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_163840 : BitSieve.Slice trialDivisors layout 45 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_180224 : BitSieve.Slice trialDivisors layout 45 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_196608 : BitSieve.Slice trialDivisors layout 45 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_212992 : BitSieve.Slice trialDivisors layout 45 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_229376 : BitSieve.Slice trialDivisors layout 45 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_245760 : BitSieve.Slice trialDivisors layout 45 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_262144 : BitSieve.Slice trialDivisors layout 45 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_278528 : BitSieve.Slice trialDivisors layout 45 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_294912 : BitSieve.Slice trialDivisors layout 45 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_311296 : BitSieve.Slice trialDivisors layout 45 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_327680 : BitSieve.Slice trialDivisors layout 45 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_344064 : BitSieve.Slice trialDivisors layout 45 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_360448 : BitSieve.Slice trialDivisors layout 45 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_376832 : BitSieve.Slice trialDivisors layout 45 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_393216 : BitSieve.Slice trialDivisors layout 45 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_409600 : BitSieve.Slice trialDivisors layout 45 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_425984 : BitSieve.Slice trialDivisors layout 45 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_442368 : BitSieve.Slice trialDivisors layout 45 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice45_458752 : BitSieve.Slice trialDivisors layout 45 458752 13155 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask45 : layout.CheckedRange 45 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 471907) (by decide +kernel) ((((slice45_0.append (slice45_16384.append slice45_32768)).append ((slice45_49152.append slice45_65536).append (slice45_81920.append slice45_98304))).append ((slice45_114688.append (slice45_131072.append slice45_147456)).append ((slice45_163840.append slice45_180224).append (slice45_196608.append slice45_212992)))).append (((slice45_229376.append (slice45_245760.append slice45_262144)).append ((slice45_278528.append slice45_294912).append (slice45_311296.append slice45_327680))).append (((slice45_344064.append slice45_360448).append (slice45_376832.append slice45_393216)).append ((slice45_409600.append slice45_425984).append (slice45_442368.append slice45_458752)))))

private theorem slice46_0 : BitSieve.Slice trialDivisors layout 46 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_16384 : BitSieve.Slice trialDivisors layout 46 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_32768 : BitSieve.Slice trialDivisors layout 46 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_49152 : BitSieve.Slice trialDivisors layout 46 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_65536 : BitSieve.Slice trialDivisors layout 46 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_81920 : BitSieve.Slice trialDivisors layout 46 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_98304 : BitSieve.Slice trialDivisors layout 46 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_114688 : BitSieve.Slice trialDivisors layout 46 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_131072 : BitSieve.Slice trialDivisors layout 46 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_147456 : BitSieve.Slice trialDivisors layout 46 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_163840 : BitSieve.Slice trialDivisors layout 46 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_180224 : BitSieve.Slice trialDivisors layout 46 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_196608 : BitSieve.Slice trialDivisors layout 46 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_212992 : BitSieve.Slice trialDivisors layout 46 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_229376 : BitSieve.Slice trialDivisors layout 46 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_245760 : BitSieve.Slice trialDivisors layout 46 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_262144 : BitSieve.Slice trialDivisors layout 46 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_278528 : BitSieve.Slice trialDivisors layout 46 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_294912 : BitSieve.Slice trialDivisors layout 46 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_311296 : BitSieve.Slice trialDivisors layout 46 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_327680 : BitSieve.Slice trialDivisors layout 46 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_344064 : BitSieve.Slice trialDivisors layout 46 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_360448 : BitSieve.Slice trialDivisors layout 46 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_376832 : BitSieve.Slice trialDivisors layout 46 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_393216 : BitSieve.Slice trialDivisors layout 46 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_409600 : BitSieve.Slice trialDivisors layout 46 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_425984 : BitSieve.Slice trialDivisors layout 46 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_442368 : BitSieve.Slice trialDivisors layout 46 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice46_458752 : BitSieve.Slice trialDivisors layout 46 458752 13626 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask46 : layout.CheckedRange 46 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 472378) (by decide +kernel) ((((slice46_0.append (slice46_16384.append slice46_32768)).append ((slice46_49152.append slice46_65536).append (slice46_81920.append slice46_98304))).append ((slice46_114688.append (slice46_131072.append slice46_147456)).append ((slice46_163840.append slice46_180224).append (slice46_196608.append slice46_212992)))).append (((slice46_229376.append (slice46_245760.append slice46_262144)).append ((slice46_278528.append slice46_294912).append (slice46_311296.append slice46_327680))).append (((slice46_344064.append slice46_360448).append (slice46_376832.append slice46_393216)).append ((slice46_409600.append slice46_425984).append (slice46_442368.append slice46_458752)))))

private theorem slice47_0 : BitSieve.Slice trialDivisors layout 47 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_16384 : BitSieve.Slice trialDivisors layout 47 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_32768 : BitSieve.Slice trialDivisors layout 47 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_49152 : BitSieve.Slice trialDivisors layout 47 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_65536 : BitSieve.Slice trialDivisors layout 47 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_81920 : BitSieve.Slice trialDivisors layout 47 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_98304 : BitSieve.Slice trialDivisors layout 47 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_114688 : BitSieve.Slice trialDivisors layout 47 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_131072 : BitSieve.Slice trialDivisors layout 47 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_147456 : BitSieve.Slice trialDivisors layout 47 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_163840 : BitSieve.Slice trialDivisors layout 47 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_180224 : BitSieve.Slice trialDivisors layout 47 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_196608 : BitSieve.Slice trialDivisors layout 47 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_212992 : BitSieve.Slice trialDivisors layout 47 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_229376 : BitSieve.Slice trialDivisors layout 47 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_245760 : BitSieve.Slice trialDivisors layout 47 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_262144 : BitSieve.Slice trialDivisors layout 47 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_278528 : BitSieve.Slice trialDivisors layout 47 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_294912 : BitSieve.Slice trialDivisors layout 47 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_311296 : BitSieve.Slice trialDivisors layout 47 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_327680 : BitSieve.Slice trialDivisors layout 47 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_344064 : BitSieve.Slice trialDivisors layout 47 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_360448 : BitSieve.Slice trialDivisors layout 47 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_376832 : BitSieve.Slice trialDivisors layout 47 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_393216 : BitSieve.Slice trialDivisors layout 47 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_409600 : BitSieve.Slice trialDivisors layout 47 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_425984 : BitSieve.Slice trialDivisors layout 47 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_442368 : BitSieve.Slice trialDivisors layout 47 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice47_458752 : BitSieve.Slice trialDivisors layout 47 458752 14099 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask47 : layout.CheckedRange 47 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 472851) (by decide +kernel) ((((slice47_0.append (slice47_16384.append slice47_32768)).append ((slice47_49152.append slice47_65536).append (slice47_81920.append slice47_98304))).append ((slice47_114688.append (slice47_131072.append slice47_147456)).append ((slice47_163840.append slice47_180224).append (slice47_196608.append slice47_212992)))).append (((slice47_229376.append (slice47_245760.append slice47_262144)).append ((slice47_278528.append slice47_294912).append (slice47_311296.append slice47_327680))).append (((slice47_344064.append slice47_360448).append (slice47_376832.append slice47_393216)).append ((slice47_409600.append slice47_425984).append (slice47_442368.append slice47_458752)))))

theorem windowRange40 : layout.CheckedRange 40 8 :=
  (((mask40.append mask41).append (mask42.append mask43)).append ((mask44.append mask45).append (mask46.append mask47)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart29
