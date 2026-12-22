module

public import Supplement.SelectedHistogramPrimePart29Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart29

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice48_0 : BitSieve.Slice trialDivisors layout 48 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_16384 : BitSieve.Slice trialDivisors layout 48 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_32768 : BitSieve.Slice trialDivisors layout 48 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_49152 : BitSieve.Slice trialDivisors layout 48 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_65536 : BitSieve.Slice trialDivisors layout 48 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_81920 : BitSieve.Slice trialDivisors layout 48 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_98304 : BitSieve.Slice trialDivisors layout 48 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_114688 : BitSieve.Slice trialDivisors layout 48 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_131072 : BitSieve.Slice trialDivisors layout 48 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_147456 : BitSieve.Slice trialDivisors layout 48 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_163840 : BitSieve.Slice trialDivisors layout 48 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_180224 : BitSieve.Slice trialDivisors layout 48 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_196608 : BitSieve.Slice trialDivisors layout 48 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_212992 : BitSieve.Slice trialDivisors layout 48 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_229376 : BitSieve.Slice trialDivisors layout 48 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_245760 : BitSieve.Slice trialDivisors layout 48 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_262144 : BitSieve.Slice trialDivisors layout 48 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_278528 : BitSieve.Slice trialDivisors layout 48 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_294912 : BitSieve.Slice trialDivisors layout 48 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_311296 : BitSieve.Slice trialDivisors layout 48 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_327680 : BitSieve.Slice trialDivisors layout 48 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_344064 : BitSieve.Slice trialDivisors layout 48 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_360448 : BitSieve.Slice trialDivisors layout 48 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_376832 : BitSieve.Slice trialDivisors layout 48 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_393216 : BitSieve.Slice trialDivisors layout 48 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_409600 : BitSieve.Slice trialDivisors layout 48 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_425984 : BitSieve.Slice trialDivisors layout 48 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_442368 : BitSieve.Slice trialDivisors layout 48 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice48_458752 : BitSieve.Slice trialDivisors layout 48 458752 14572 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask48 : layout.CheckedRange 48 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 473324) (by decide +kernel) ((((slice48_0.append (slice48_16384.append slice48_32768)).append ((slice48_49152.append slice48_65536).append (slice48_81920.append slice48_98304))).append ((slice48_114688.append (slice48_131072.append slice48_147456)).append ((slice48_163840.append slice48_180224).append (slice48_196608.append slice48_212992)))).append (((slice48_229376.append (slice48_245760.append slice48_262144)).append ((slice48_278528.append slice48_294912).append (slice48_311296.append slice48_327680))).append (((slice48_344064.append slice48_360448).append (slice48_376832.append slice48_393216)).append ((slice48_409600.append slice48_425984).append (slice48_442368.append slice48_458752)))))

private theorem slice49_0 : BitSieve.Slice trialDivisors layout 49 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_16384 : BitSieve.Slice trialDivisors layout 49 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_32768 : BitSieve.Slice trialDivisors layout 49 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_49152 : BitSieve.Slice trialDivisors layout 49 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_65536 : BitSieve.Slice trialDivisors layout 49 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_81920 : BitSieve.Slice trialDivisors layout 49 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_98304 : BitSieve.Slice trialDivisors layout 49 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_114688 : BitSieve.Slice trialDivisors layout 49 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_131072 : BitSieve.Slice trialDivisors layout 49 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_147456 : BitSieve.Slice trialDivisors layout 49 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_163840 : BitSieve.Slice trialDivisors layout 49 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_180224 : BitSieve.Slice trialDivisors layout 49 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_196608 : BitSieve.Slice trialDivisors layout 49 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_212992 : BitSieve.Slice trialDivisors layout 49 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_229376 : BitSieve.Slice trialDivisors layout 49 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_245760 : BitSieve.Slice trialDivisors layout 49 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_262144 : BitSieve.Slice trialDivisors layout 49 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_278528 : BitSieve.Slice trialDivisors layout 49 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_294912 : BitSieve.Slice trialDivisors layout 49 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_311296 : BitSieve.Slice trialDivisors layout 49 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_327680 : BitSieve.Slice trialDivisors layout 49 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_344064 : BitSieve.Slice trialDivisors layout 49 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_360448 : BitSieve.Slice trialDivisors layout 49 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_376832 : BitSieve.Slice trialDivisors layout 49 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_393216 : BitSieve.Slice trialDivisors layout 49 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_409600 : BitSieve.Slice trialDivisors layout 49 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_425984 : BitSieve.Slice trialDivisors layout 49 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_442368 : BitSieve.Slice trialDivisors layout 49 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice49_458752 : BitSieve.Slice trialDivisors layout 49 458752 15046 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask49 : layout.CheckedRange 49 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 473798) (by decide +kernel) ((((slice49_0.append (slice49_16384.append slice49_32768)).append ((slice49_49152.append slice49_65536).append (slice49_81920.append slice49_98304))).append ((slice49_114688.append (slice49_131072.append slice49_147456)).append ((slice49_163840.append slice49_180224).append (slice49_196608.append slice49_212992)))).append (((slice49_229376.append (slice49_245760.append slice49_262144)).append ((slice49_278528.append slice49_294912).append (slice49_311296.append slice49_327680))).append (((slice49_344064.append slice49_360448).append (slice49_376832.append slice49_393216)).append ((slice49_409600.append slice49_425984).append (slice49_442368.append slice49_458752)))))

private theorem slice50_0 : BitSieve.Slice trialDivisors layout 50 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_16384 : BitSieve.Slice trialDivisors layout 50 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_32768 : BitSieve.Slice trialDivisors layout 50 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_49152 : BitSieve.Slice trialDivisors layout 50 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_65536 : BitSieve.Slice trialDivisors layout 50 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_81920 : BitSieve.Slice trialDivisors layout 50 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_98304 : BitSieve.Slice trialDivisors layout 50 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_114688 : BitSieve.Slice trialDivisors layout 50 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_131072 : BitSieve.Slice trialDivisors layout 50 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_147456 : BitSieve.Slice trialDivisors layout 50 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_163840 : BitSieve.Slice trialDivisors layout 50 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_180224 : BitSieve.Slice trialDivisors layout 50 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_196608 : BitSieve.Slice trialDivisors layout 50 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_212992 : BitSieve.Slice trialDivisors layout 50 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_229376 : BitSieve.Slice trialDivisors layout 50 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_245760 : BitSieve.Slice trialDivisors layout 50 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_262144 : BitSieve.Slice trialDivisors layout 50 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_278528 : BitSieve.Slice trialDivisors layout 50 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_294912 : BitSieve.Slice trialDivisors layout 50 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_311296 : BitSieve.Slice trialDivisors layout 50 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_327680 : BitSieve.Slice trialDivisors layout 50 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_344064 : BitSieve.Slice trialDivisors layout 50 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_360448 : BitSieve.Slice trialDivisors layout 50 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_376832 : BitSieve.Slice trialDivisors layout 50 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_393216 : BitSieve.Slice trialDivisors layout 50 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_409600 : BitSieve.Slice trialDivisors layout 50 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_425984 : BitSieve.Slice trialDivisors layout 50 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_442368 : BitSieve.Slice trialDivisors layout 50 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice50_458752 : BitSieve.Slice trialDivisors layout 50 458752 15519 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask50 : layout.CheckedRange 50 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 474271) (by decide +kernel) ((((slice50_0.append (slice50_16384.append slice50_32768)).append ((slice50_49152.append slice50_65536).append (slice50_81920.append slice50_98304))).append ((slice50_114688.append (slice50_131072.append slice50_147456)).append ((slice50_163840.append slice50_180224).append (slice50_196608.append slice50_212992)))).append (((slice50_229376.append (slice50_245760.append slice50_262144)).append ((slice50_278528.append slice50_294912).append (slice50_311296.append slice50_327680))).append (((slice50_344064.append slice50_360448).append (slice50_376832.append slice50_393216)).append ((slice50_409600.append slice50_425984).append (slice50_442368.append slice50_458752)))))

private theorem slice51_0 : BitSieve.Slice trialDivisors layout 51 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_16384 : BitSieve.Slice trialDivisors layout 51 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_32768 : BitSieve.Slice trialDivisors layout 51 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_49152 : BitSieve.Slice trialDivisors layout 51 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_65536 : BitSieve.Slice trialDivisors layout 51 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_81920 : BitSieve.Slice trialDivisors layout 51 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_98304 : BitSieve.Slice trialDivisors layout 51 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_114688 : BitSieve.Slice trialDivisors layout 51 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_131072 : BitSieve.Slice trialDivisors layout 51 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_147456 : BitSieve.Slice trialDivisors layout 51 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_163840 : BitSieve.Slice trialDivisors layout 51 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_180224 : BitSieve.Slice trialDivisors layout 51 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_196608 : BitSieve.Slice trialDivisors layout 51 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_212992 : BitSieve.Slice trialDivisors layout 51 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_229376 : BitSieve.Slice trialDivisors layout 51 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_245760 : BitSieve.Slice trialDivisors layout 51 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_262144 : BitSieve.Slice trialDivisors layout 51 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_278528 : BitSieve.Slice trialDivisors layout 51 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_294912 : BitSieve.Slice trialDivisors layout 51 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_311296 : BitSieve.Slice trialDivisors layout 51 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_327680 : BitSieve.Slice trialDivisors layout 51 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_344064 : BitSieve.Slice trialDivisors layout 51 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_360448 : BitSieve.Slice trialDivisors layout 51 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_376832 : BitSieve.Slice trialDivisors layout 51 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_393216 : BitSieve.Slice trialDivisors layout 51 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_409600 : BitSieve.Slice trialDivisors layout 51 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_425984 : BitSieve.Slice trialDivisors layout 51 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_442368 : BitSieve.Slice trialDivisors layout 51 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice51_458752 : BitSieve.Slice trialDivisors layout 51 458752 15993 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask51 : layout.CheckedRange 51 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 474745) (by decide +kernel) ((((slice51_0.append (slice51_16384.append slice51_32768)).append ((slice51_49152.append slice51_65536).append (slice51_81920.append slice51_98304))).append ((slice51_114688.append (slice51_131072.append slice51_147456)).append ((slice51_163840.append slice51_180224).append (slice51_196608.append slice51_212992)))).append (((slice51_229376.append (slice51_245760.append slice51_262144)).append ((slice51_278528.append slice51_294912).append (slice51_311296.append slice51_327680))).append (((slice51_344064.append slice51_360448).append (slice51_376832.append slice51_393216)).append ((slice51_409600.append slice51_425984).append (slice51_442368.append slice51_458752)))))

private theorem slice52_0 : BitSieve.Slice trialDivisors layout 52 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_16384 : BitSieve.Slice trialDivisors layout 52 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_32768 : BitSieve.Slice trialDivisors layout 52 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_49152 : BitSieve.Slice trialDivisors layout 52 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_65536 : BitSieve.Slice trialDivisors layout 52 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_81920 : BitSieve.Slice trialDivisors layout 52 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_98304 : BitSieve.Slice trialDivisors layout 52 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_114688 : BitSieve.Slice trialDivisors layout 52 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_131072 : BitSieve.Slice trialDivisors layout 52 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_147456 : BitSieve.Slice trialDivisors layout 52 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_163840 : BitSieve.Slice trialDivisors layout 52 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_180224 : BitSieve.Slice trialDivisors layout 52 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_196608 : BitSieve.Slice trialDivisors layout 52 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_212992 : BitSieve.Slice trialDivisors layout 52 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_229376 : BitSieve.Slice trialDivisors layout 52 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_245760 : BitSieve.Slice trialDivisors layout 52 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_262144 : BitSieve.Slice trialDivisors layout 52 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_278528 : BitSieve.Slice trialDivisors layout 52 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_294912 : BitSieve.Slice trialDivisors layout 52 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_311296 : BitSieve.Slice trialDivisors layout 52 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_327680 : BitSieve.Slice trialDivisors layout 52 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_344064 : BitSieve.Slice trialDivisors layout 52 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_360448 : BitSieve.Slice trialDivisors layout 52 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_376832 : BitSieve.Slice trialDivisors layout 52 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_393216 : BitSieve.Slice trialDivisors layout 52 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_409600 : BitSieve.Slice trialDivisors layout 52 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_425984 : BitSieve.Slice trialDivisors layout 52 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_442368 : BitSieve.Slice trialDivisors layout 52 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_458752 : BitSieve.Slice trialDivisors layout 52 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice52_475136 : BitSieve.Slice trialDivisors layout 52 475136 84 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask52 : layout.CheckedRange 52 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 475220) (by decide +kernel) ((((slice52_0.append (slice52_16384.append slice52_32768)).append ((slice52_49152.append slice52_65536).append (slice52_81920.append slice52_98304))).append (((slice52_114688.append slice52_131072).append (slice52_147456.append slice52_163840)).append ((slice52_180224.append slice52_196608).append (slice52_212992.append slice52_229376)))).append (((slice52_245760.append (slice52_262144.append slice52_278528)).append ((slice52_294912.append slice52_311296).append (slice52_327680.append slice52_344064))).append (((slice52_360448.append slice52_376832).append (slice52_393216.append slice52_409600)).append ((slice52_425984.append slice52_442368).append (slice52_458752.append slice52_475136)))))

private theorem slice53_0 : BitSieve.Slice trialDivisors layout 53 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_16384 : BitSieve.Slice trialDivisors layout 53 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_32768 : BitSieve.Slice trialDivisors layout 53 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_49152 : BitSieve.Slice trialDivisors layout 53 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_65536 : BitSieve.Slice trialDivisors layout 53 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_81920 : BitSieve.Slice trialDivisors layout 53 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_98304 : BitSieve.Slice trialDivisors layout 53 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_114688 : BitSieve.Slice trialDivisors layout 53 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_131072 : BitSieve.Slice trialDivisors layout 53 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_147456 : BitSieve.Slice trialDivisors layout 53 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_163840 : BitSieve.Slice trialDivisors layout 53 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_180224 : BitSieve.Slice trialDivisors layout 53 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_196608 : BitSieve.Slice trialDivisors layout 53 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_212992 : BitSieve.Slice trialDivisors layout 53 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_229376 : BitSieve.Slice trialDivisors layout 53 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_245760 : BitSieve.Slice trialDivisors layout 53 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_262144 : BitSieve.Slice trialDivisors layout 53 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_278528 : BitSieve.Slice trialDivisors layout 53 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_294912 : BitSieve.Slice trialDivisors layout 53 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_311296 : BitSieve.Slice trialDivisors layout 53 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_327680 : BitSieve.Slice trialDivisors layout 53 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_344064 : BitSieve.Slice trialDivisors layout 53 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_360448 : BitSieve.Slice trialDivisors layout 53 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_376832 : BitSieve.Slice trialDivisors layout 53 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_393216 : BitSieve.Slice trialDivisors layout 53 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_409600 : BitSieve.Slice trialDivisors layout 53 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_425984 : BitSieve.Slice trialDivisors layout 53 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_442368 : BitSieve.Slice trialDivisors layout 53 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_458752 : BitSieve.Slice trialDivisors layout 53 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice53_475136 : BitSieve.Slice trialDivisors layout 53 475136 560 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask53 : layout.CheckedRange 53 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 475696) (by decide +kernel) ((((slice53_0.append (slice53_16384.append slice53_32768)).append ((slice53_49152.append slice53_65536).append (slice53_81920.append slice53_98304))).append (((slice53_114688.append slice53_131072).append (slice53_147456.append slice53_163840)).append ((slice53_180224.append slice53_196608).append (slice53_212992.append slice53_229376)))).append (((slice53_245760.append (slice53_262144.append slice53_278528)).append ((slice53_294912.append slice53_311296).append (slice53_327680.append slice53_344064))).append (((slice53_360448.append slice53_376832).append (slice53_393216.append slice53_409600)).append ((slice53_425984.append slice53_442368).append (slice53_458752.append slice53_475136)))))

private theorem slice54_0 : BitSieve.Slice trialDivisors layout 54 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_16384 : BitSieve.Slice trialDivisors layout 54 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_32768 : BitSieve.Slice trialDivisors layout 54 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_49152 : BitSieve.Slice trialDivisors layout 54 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_65536 : BitSieve.Slice trialDivisors layout 54 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_81920 : BitSieve.Slice trialDivisors layout 54 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_98304 : BitSieve.Slice trialDivisors layout 54 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_114688 : BitSieve.Slice trialDivisors layout 54 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_131072 : BitSieve.Slice trialDivisors layout 54 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_147456 : BitSieve.Slice trialDivisors layout 54 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_163840 : BitSieve.Slice trialDivisors layout 54 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_180224 : BitSieve.Slice trialDivisors layout 54 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_196608 : BitSieve.Slice trialDivisors layout 54 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_212992 : BitSieve.Slice trialDivisors layout 54 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_229376 : BitSieve.Slice trialDivisors layout 54 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_245760 : BitSieve.Slice trialDivisors layout 54 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_262144 : BitSieve.Slice trialDivisors layout 54 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_278528 : BitSieve.Slice trialDivisors layout 54 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_294912 : BitSieve.Slice trialDivisors layout 54 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_311296 : BitSieve.Slice trialDivisors layout 54 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_327680 : BitSieve.Slice trialDivisors layout 54 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_344064 : BitSieve.Slice trialDivisors layout 54 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_360448 : BitSieve.Slice trialDivisors layout 54 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_376832 : BitSieve.Slice trialDivisors layout 54 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_393216 : BitSieve.Slice trialDivisors layout 54 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_409600 : BitSieve.Slice trialDivisors layout 54 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_425984 : BitSieve.Slice trialDivisors layout 54 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_442368 : BitSieve.Slice trialDivisors layout 54 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_458752 : BitSieve.Slice trialDivisors layout 54 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice54_475136 : BitSieve.Slice trialDivisors layout 54 475136 1035 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask54 : layout.CheckedRange 54 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 476171) (by decide +kernel) ((((slice54_0.append (slice54_16384.append slice54_32768)).append ((slice54_49152.append slice54_65536).append (slice54_81920.append slice54_98304))).append (((slice54_114688.append slice54_131072).append (slice54_147456.append slice54_163840)).append ((slice54_180224.append slice54_196608).append (slice54_212992.append slice54_229376)))).append (((slice54_245760.append (slice54_262144.append slice54_278528)).append ((slice54_294912.append slice54_311296).append (slice54_327680.append slice54_344064))).append (((slice54_360448.append slice54_376832).append (slice54_393216.append slice54_409600)).append ((slice54_425984.append slice54_442368).append (slice54_458752.append slice54_475136)))))

private theorem slice55_0 : BitSieve.Slice trialDivisors layout 55 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_16384 : BitSieve.Slice trialDivisors layout 55 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_32768 : BitSieve.Slice trialDivisors layout 55 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_49152 : BitSieve.Slice trialDivisors layout 55 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_65536 : BitSieve.Slice trialDivisors layout 55 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_81920 : BitSieve.Slice trialDivisors layout 55 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_98304 : BitSieve.Slice trialDivisors layout 55 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_114688 : BitSieve.Slice trialDivisors layout 55 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_131072 : BitSieve.Slice trialDivisors layout 55 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_147456 : BitSieve.Slice trialDivisors layout 55 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_163840 : BitSieve.Slice trialDivisors layout 55 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_180224 : BitSieve.Slice trialDivisors layout 55 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_196608 : BitSieve.Slice trialDivisors layout 55 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_212992 : BitSieve.Slice trialDivisors layout 55 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_229376 : BitSieve.Slice trialDivisors layout 55 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_245760 : BitSieve.Slice trialDivisors layout 55 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_262144 : BitSieve.Slice trialDivisors layout 55 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_278528 : BitSieve.Slice trialDivisors layout 55 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_294912 : BitSieve.Slice trialDivisors layout 55 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_311296 : BitSieve.Slice trialDivisors layout 55 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_327680 : BitSieve.Slice trialDivisors layout 55 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_344064 : BitSieve.Slice trialDivisors layout 55 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_360448 : BitSieve.Slice trialDivisors layout 55 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_376832 : BitSieve.Slice trialDivisors layout 55 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_393216 : BitSieve.Slice trialDivisors layout 55 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_409600 : BitSieve.Slice trialDivisors layout 55 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_425984 : BitSieve.Slice trialDivisors layout 55 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_442368 : BitSieve.Slice trialDivisors layout 55 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_458752 : BitSieve.Slice trialDivisors layout 55 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice55_475136 : BitSieve.Slice trialDivisors layout 55 475136 1511 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask55 : layout.CheckedRange 55 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 476647) (by decide +kernel) ((((slice55_0.append (slice55_16384.append slice55_32768)).append ((slice55_49152.append slice55_65536).append (slice55_81920.append slice55_98304))).append (((slice55_114688.append slice55_131072).append (slice55_147456.append slice55_163840)).append ((slice55_180224.append slice55_196608).append (slice55_212992.append slice55_229376)))).append (((slice55_245760.append (slice55_262144.append slice55_278528)).append ((slice55_294912.append slice55_311296).append (slice55_327680.append slice55_344064))).append (((slice55_360448.append slice55_376832).append (slice55_393216.append slice55_409600)).append ((slice55_425984.append slice55_442368).append (slice55_458752.append slice55_475136)))))

theorem windowRange48 : layout.CheckedRange 48 8 :=
  (((mask48.append mask49).append (mask50.append mask51)).append ((mask52.append mask53).append (mask54.append mask55)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart29
