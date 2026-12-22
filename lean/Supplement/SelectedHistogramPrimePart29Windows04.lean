module

public import Supplement.SelectedHistogramPrimePart29Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart29

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice32_0 : BitSieve.Slice trialDivisors layout 32 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_16384 : BitSieve.Slice trialDivisors layout 32 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_32768 : BitSieve.Slice trialDivisors layout 32 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_49152 : BitSieve.Slice trialDivisors layout 32 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_65536 : BitSieve.Slice trialDivisors layout 32 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_81920 : BitSieve.Slice trialDivisors layout 32 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_98304 : BitSieve.Slice trialDivisors layout 32 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_114688 : BitSieve.Slice trialDivisors layout 32 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_131072 : BitSieve.Slice trialDivisors layout 32 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_147456 : BitSieve.Slice trialDivisors layout 32 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_163840 : BitSieve.Slice trialDivisors layout 32 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_180224 : BitSieve.Slice trialDivisors layout 32 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_196608 : BitSieve.Slice trialDivisors layout 32 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_212992 : BitSieve.Slice trialDivisors layout 32 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_229376 : BitSieve.Slice trialDivisors layout 32 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_245760 : BitSieve.Slice trialDivisors layout 32 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_262144 : BitSieve.Slice trialDivisors layout 32 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_278528 : BitSieve.Slice trialDivisors layout 32 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_294912 : BitSieve.Slice trialDivisors layout 32 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_311296 : BitSieve.Slice trialDivisors layout 32 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_327680 : BitSieve.Slice trialDivisors layout 32 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_344064 : BitSieve.Slice trialDivisors layout 32 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_360448 : BitSieve.Slice trialDivisors layout 32 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_376832 : BitSieve.Slice trialDivisors layout 32 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_393216 : BitSieve.Slice trialDivisors layout 32 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_409600 : BitSieve.Slice trialDivisors layout 32 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_425984 : BitSieve.Slice trialDivisors layout 32 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_442368 : BitSieve.Slice trialDivisors layout 32 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice32_458752 : BitSieve.Slice trialDivisors layout 32 458752 7062 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask32 : layout.CheckedRange 32 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 465814) (by decide +kernel) ((((slice32_0.append (slice32_16384.append slice32_32768)).append ((slice32_49152.append slice32_65536).append (slice32_81920.append slice32_98304))).append ((slice32_114688.append (slice32_131072.append slice32_147456)).append ((slice32_163840.append slice32_180224).append (slice32_196608.append slice32_212992)))).append (((slice32_229376.append (slice32_245760.append slice32_262144)).append ((slice32_278528.append slice32_294912).append (slice32_311296.append slice32_327680))).append (((slice32_344064.append slice32_360448).append (slice32_376832.append slice32_393216)).append ((slice32_409600.append slice32_425984).append (slice32_442368.append slice32_458752)))))

private theorem slice33_0 : BitSieve.Slice trialDivisors layout 33 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_16384 : BitSieve.Slice trialDivisors layout 33 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_32768 : BitSieve.Slice trialDivisors layout 33 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_49152 : BitSieve.Slice trialDivisors layout 33 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_65536 : BitSieve.Slice trialDivisors layout 33 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_81920 : BitSieve.Slice trialDivisors layout 33 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_98304 : BitSieve.Slice trialDivisors layout 33 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_114688 : BitSieve.Slice trialDivisors layout 33 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_131072 : BitSieve.Slice trialDivisors layout 33 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_147456 : BitSieve.Slice trialDivisors layout 33 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_163840 : BitSieve.Slice trialDivisors layout 33 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_180224 : BitSieve.Slice trialDivisors layout 33 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_196608 : BitSieve.Slice trialDivisors layout 33 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_212992 : BitSieve.Slice trialDivisors layout 33 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_229376 : BitSieve.Slice trialDivisors layout 33 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_245760 : BitSieve.Slice trialDivisors layout 33 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_262144 : BitSieve.Slice trialDivisors layout 33 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_278528 : BitSieve.Slice trialDivisors layout 33 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_294912 : BitSieve.Slice trialDivisors layout 33 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_311296 : BitSieve.Slice trialDivisors layout 33 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_327680 : BitSieve.Slice trialDivisors layout 33 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_344064 : BitSieve.Slice trialDivisors layout 33 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_360448 : BitSieve.Slice trialDivisors layout 33 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_376832 : BitSieve.Slice trialDivisors layout 33 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_393216 : BitSieve.Slice trialDivisors layout 33 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_409600 : BitSieve.Slice trialDivisors layout 33 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_425984 : BitSieve.Slice trialDivisors layout 33 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_442368 : BitSieve.Slice trialDivisors layout 33 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice33_458752 : BitSieve.Slice trialDivisors layout 33 458752 7529 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask33 : layout.CheckedRange 33 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 466281) (by decide +kernel) ((((slice33_0.append (slice33_16384.append slice33_32768)).append ((slice33_49152.append slice33_65536).append (slice33_81920.append slice33_98304))).append ((slice33_114688.append (slice33_131072.append slice33_147456)).append ((slice33_163840.append slice33_180224).append (slice33_196608.append slice33_212992)))).append (((slice33_229376.append (slice33_245760.append slice33_262144)).append ((slice33_278528.append slice33_294912).append (slice33_311296.append slice33_327680))).append (((slice33_344064.append slice33_360448).append (slice33_376832.append slice33_393216)).append ((slice33_409600.append slice33_425984).append (slice33_442368.append slice33_458752)))))

private theorem slice34_0 : BitSieve.Slice trialDivisors layout 34 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_16384 : BitSieve.Slice trialDivisors layout 34 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_32768 : BitSieve.Slice trialDivisors layout 34 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_49152 : BitSieve.Slice trialDivisors layout 34 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_65536 : BitSieve.Slice trialDivisors layout 34 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_81920 : BitSieve.Slice trialDivisors layout 34 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_98304 : BitSieve.Slice trialDivisors layout 34 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_114688 : BitSieve.Slice trialDivisors layout 34 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_131072 : BitSieve.Slice trialDivisors layout 34 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_147456 : BitSieve.Slice trialDivisors layout 34 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_163840 : BitSieve.Slice trialDivisors layout 34 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_180224 : BitSieve.Slice trialDivisors layout 34 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_196608 : BitSieve.Slice trialDivisors layout 34 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_212992 : BitSieve.Slice trialDivisors layout 34 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_229376 : BitSieve.Slice trialDivisors layout 34 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_245760 : BitSieve.Slice trialDivisors layout 34 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_262144 : BitSieve.Slice trialDivisors layout 34 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_278528 : BitSieve.Slice trialDivisors layout 34 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_294912 : BitSieve.Slice trialDivisors layout 34 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_311296 : BitSieve.Slice trialDivisors layout 34 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_327680 : BitSieve.Slice trialDivisors layout 34 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_344064 : BitSieve.Slice trialDivisors layout 34 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_360448 : BitSieve.Slice trialDivisors layout 34 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_376832 : BitSieve.Slice trialDivisors layout 34 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_393216 : BitSieve.Slice trialDivisors layout 34 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_409600 : BitSieve.Slice trialDivisors layout 34 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_425984 : BitSieve.Slice trialDivisors layout 34 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_442368 : BitSieve.Slice trialDivisors layout 34 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice34_458752 : BitSieve.Slice trialDivisors layout 34 458752 7995 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask34 : layout.CheckedRange 34 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 466747) (by decide +kernel) ((((slice34_0.append (slice34_16384.append slice34_32768)).append ((slice34_49152.append slice34_65536).append (slice34_81920.append slice34_98304))).append ((slice34_114688.append (slice34_131072.append slice34_147456)).append ((slice34_163840.append slice34_180224).append (slice34_196608.append slice34_212992)))).append (((slice34_229376.append (slice34_245760.append slice34_262144)).append ((slice34_278528.append slice34_294912).append (slice34_311296.append slice34_327680))).append (((slice34_344064.append slice34_360448).append (slice34_376832.append slice34_393216)).append ((slice34_409600.append slice34_425984).append (slice34_442368.append slice34_458752)))))

private theorem slice35_0 : BitSieve.Slice trialDivisors layout 35 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_16384 : BitSieve.Slice trialDivisors layout 35 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_32768 : BitSieve.Slice trialDivisors layout 35 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_49152 : BitSieve.Slice trialDivisors layout 35 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_65536 : BitSieve.Slice trialDivisors layout 35 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_81920 : BitSieve.Slice trialDivisors layout 35 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_98304 : BitSieve.Slice trialDivisors layout 35 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_114688 : BitSieve.Slice trialDivisors layout 35 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_131072 : BitSieve.Slice trialDivisors layout 35 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_147456 : BitSieve.Slice trialDivisors layout 35 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_163840 : BitSieve.Slice trialDivisors layout 35 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_180224 : BitSieve.Slice trialDivisors layout 35 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_196608 : BitSieve.Slice trialDivisors layout 35 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_212992 : BitSieve.Slice trialDivisors layout 35 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_229376 : BitSieve.Slice trialDivisors layout 35 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_245760 : BitSieve.Slice trialDivisors layout 35 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_262144 : BitSieve.Slice trialDivisors layout 35 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_278528 : BitSieve.Slice trialDivisors layout 35 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_294912 : BitSieve.Slice trialDivisors layout 35 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_311296 : BitSieve.Slice trialDivisors layout 35 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_327680 : BitSieve.Slice trialDivisors layout 35 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_344064 : BitSieve.Slice trialDivisors layout 35 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_360448 : BitSieve.Slice trialDivisors layout 35 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_376832 : BitSieve.Slice trialDivisors layout 35 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_393216 : BitSieve.Slice trialDivisors layout 35 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_409600 : BitSieve.Slice trialDivisors layout 35 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_425984 : BitSieve.Slice trialDivisors layout 35 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_442368 : BitSieve.Slice trialDivisors layout 35 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice35_458752 : BitSieve.Slice trialDivisors layout 35 458752 8461 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask35 : layout.CheckedRange 35 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 467213) (by decide +kernel) ((((slice35_0.append (slice35_16384.append slice35_32768)).append ((slice35_49152.append slice35_65536).append (slice35_81920.append slice35_98304))).append ((slice35_114688.append (slice35_131072.append slice35_147456)).append ((slice35_163840.append slice35_180224).append (slice35_196608.append slice35_212992)))).append (((slice35_229376.append (slice35_245760.append slice35_262144)).append ((slice35_278528.append slice35_294912).append (slice35_311296.append slice35_327680))).append (((slice35_344064.append slice35_360448).append (slice35_376832.append slice35_393216)).append ((slice35_409600.append slice35_425984).append (slice35_442368.append slice35_458752)))))

private theorem slice36_0 : BitSieve.Slice trialDivisors layout 36 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_16384 : BitSieve.Slice trialDivisors layout 36 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_32768 : BitSieve.Slice trialDivisors layout 36 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_49152 : BitSieve.Slice trialDivisors layout 36 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_65536 : BitSieve.Slice trialDivisors layout 36 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_81920 : BitSieve.Slice trialDivisors layout 36 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_98304 : BitSieve.Slice trialDivisors layout 36 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_114688 : BitSieve.Slice trialDivisors layout 36 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_131072 : BitSieve.Slice trialDivisors layout 36 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_147456 : BitSieve.Slice trialDivisors layout 36 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_163840 : BitSieve.Slice trialDivisors layout 36 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_180224 : BitSieve.Slice trialDivisors layout 36 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_196608 : BitSieve.Slice trialDivisors layout 36 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_212992 : BitSieve.Slice trialDivisors layout 36 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_229376 : BitSieve.Slice trialDivisors layout 36 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_245760 : BitSieve.Slice trialDivisors layout 36 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_262144 : BitSieve.Slice trialDivisors layout 36 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_278528 : BitSieve.Slice trialDivisors layout 36 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_294912 : BitSieve.Slice trialDivisors layout 36 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_311296 : BitSieve.Slice trialDivisors layout 36 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_327680 : BitSieve.Slice trialDivisors layout 36 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_344064 : BitSieve.Slice trialDivisors layout 36 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_360448 : BitSieve.Slice trialDivisors layout 36 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_376832 : BitSieve.Slice trialDivisors layout 36 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_393216 : BitSieve.Slice trialDivisors layout 36 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_409600 : BitSieve.Slice trialDivisors layout 36 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_425984 : BitSieve.Slice trialDivisors layout 36 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_442368 : BitSieve.Slice trialDivisors layout 36 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice36_458752 : BitSieve.Slice trialDivisors layout 36 458752 8929 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask36 : layout.CheckedRange 36 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 467681) (by decide +kernel) ((((slice36_0.append (slice36_16384.append slice36_32768)).append ((slice36_49152.append slice36_65536).append (slice36_81920.append slice36_98304))).append ((slice36_114688.append (slice36_131072.append slice36_147456)).append ((slice36_163840.append slice36_180224).append (slice36_196608.append slice36_212992)))).append (((slice36_229376.append (slice36_245760.append slice36_262144)).append ((slice36_278528.append slice36_294912).append (slice36_311296.append slice36_327680))).append (((slice36_344064.append slice36_360448).append (slice36_376832.append slice36_393216)).append ((slice36_409600.append slice36_425984).append (slice36_442368.append slice36_458752)))))

private theorem slice37_0 : BitSieve.Slice trialDivisors layout 37 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_16384 : BitSieve.Slice trialDivisors layout 37 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_32768 : BitSieve.Slice trialDivisors layout 37 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_49152 : BitSieve.Slice trialDivisors layout 37 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_65536 : BitSieve.Slice trialDivisors layout 37 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_81920 : BitSieve.Slice trialDivisors layout 37 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_98304 : BitSieve.Slice trialDivisors layout 37 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_114688 : BitSieve.Slice trialDivisors layout 37 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_131072 : BitSieve.Slice trialDivisors layout 37 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_147456 : BitSieve.Slice trialDivisors layout 37 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_163840 : BitSieve.Slice trialDivisors layout 37 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_180224 : BitSieve.Slice trialDivisors layout 37 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_196608 : BitSieve.Slice trialDivisors layout 37 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_212992 : BitSieve.Slice trialDivisors layout 37 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_229376 : BitSieve.Slice trialDivisors layout 37 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_245760 : BitSieve.Slice trialDivisors layout 37 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_262144 : BitSieve.Slice trialDivisors layout 37 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_278528 : BitSieve.Slice trialDivisors layout 37 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_294912 : BitSieve.Slice trialDivisors layout 37 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_311296 : BitSieve.Slice trialDivisors layout 37 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_327680 : BitSieve.Slice trialDivisors layout 37 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_344064 : BitSieve.Slice trialDivisors layout 37 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_360448 : BitSieve.Slice trialDivisors layout 37 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_376832 : BitSieve.Slice trialDivisors layout 37 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_393216 : BitSieve.Slice trialDivisors layout 37 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_409600 : BitSieve.Slice trialDivisors layout 37 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_425984 : BitSieve.Slice trialDivisors layout 37 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_442368 : BitSieve.Slice trialDivisors layout 37 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice37_458752 : BitSieve.Slice trialDivisors layout 37 458752 9397 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask37 : layout.CheckedRange 37 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 468149) (by decide +kernel) ((((slice37_0.append (slice37_16384.append slice37_32768)).append ((slice37_49152.append slice37_65536).append (slice37_81920.append slice37_98304))).append ((slice37_114688.append (slice37_131072.append slice37_147456)).append ((slice37_163840.append slice37_180224).append (slice37_196608.append slice37_212992)))).append (((slice37_229376.append (slice37_245760.append slice37_262144)).append ((slice37_278528.append slice37_294912).append (slice37_311296.append slice37_327680))).append (((slice37_344064.append slice37_360448).append (slice37_376832.append slice37_393216)).append ((slice37_409600.append slice37_425984).append (slice37_442368.append slice37_458752)))))

private theorem slice38_0 : BitSieve.Slice trialDivisors layout 38 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_16384 : BitSieve.Slice trialDivisors layout 38 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_32768 : BitSieve.Slice trialDivisors layout 38 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_49152 : BitSieve.Slice trialDivisors layout 38 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_65536 : BitSieve.Slice trialDivisors layout 38 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_81920 : BitSieve.Slice trialDivisors layout 38 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_98304 : BitSieve.Slice trialDivisors layout 38 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_114688 : BitSieve.Slice trialDivisors layout 38 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_131072 : BitSieve.Slice trialDivisors layout 38 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_147456 : BitSieve.Slice trialDivisors layout 38 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_163840 : BitSieve.Slice trialDivisors layout 38 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_180224 : BitSieve.Slice trialDivisors layout 38 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_196608 : BitSieve.Slice trialDivisors layout 38 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_212992 : BitSieve.Slice trialDivisors layout 38 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_229376 : BitSieve.Slice trialDivisors layout 38 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_245760 : BitSieve.Slice trialDivisors layout 38 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_262144 : BitSieve.Slice trialDivisors layout 38 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_278528 : BitSieve.Slice trialDivisors layout 38 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_294912 : BitSieve.Slice trialDivisors layout 38 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_311296 : BitSieve.Slice trialDivisors layout 38 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_327680 : BitSieve.Slice trialDivisors layout 38 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_344064 : BitSieve.Slice trialDivisors layout 38 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_360448 : BitSieve.Slice trialDivisors layout 38 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_376832 : BitSieve.Slice trialDivisors layout 38 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_393216 : BitSieve.Slice trialDivisors layout 38 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_409600 : BitSieve.Slice trialDivisors layout 38 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_425984 : BitSieve.Slice trialDivisors layout 38 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_442368 : BitSieve.Slice trialDivisors layout 38 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice38_458752 : BitSieve.Slice trialDivisors layout 38 458752 9864 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask38 : layout.CheckedRange 38 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 468616) (by decide +kernel) ((((slice38_0.append (slice38_16384.append slice38_32768)).append ((slice38_49152.append slice38_65536).append (slice38_81920.append slice38_98304))).append ((slice38_114688.append (slice38_131072.append slice38_147456)).append ((slice38_163840.append slice38_180224).append (slice38_196608.append slice38_212992)))).append (((slice38_229376.append (slice38_245760.append slice38_262144)).append ((slice38_278528.append slice38_294912).append (slice38_311296.append slice38_327680))).append (((slice38_344064.append slice38_360448).append (slice38_376832.append slice38_393216)).append ((slice38_409600.append slice38_425984).append (slice38_442368.append slice38_458752)))))

private theorem slice39_0 : BitSieve.Slice trialDivisors layout 39 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_16384 : BitSieve.Slice trialDivisors layout 39 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_32768 : BitSieve.Slice trialDivisors layout 39 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_49152 : BitSieve.Slice trialDivisors layout 39 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_65536 : BitSieve.Slice trialDivisors layout 39 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_81920 : BitSieve.Slice trialDivisors layout 39 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_98304 : BitSieve.Slice trialDivisors layout 39 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_114688 : BitSieve.Slice trialDivisors layout 39 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_131072 : BitSieve.Slice trialDivisors layout 39 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_147456 : BitSieve.Slice trialDivisors layout 39 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_163840 : BitSieve.Slice trialDivisors layout 39 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_180224 : BitSieve.Slice trialDivisors layout 39 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_196608 : BitSieve.Slice trialDivisors layout 39 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_212992 : BitSieve.Slice trialDivisors layout 39 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_229376 : BitSieve.Slice trialDivisors layout 39 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_245760 : BitSieve.Slice trialDivisors layout 39 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_262144 : BitSieve.Slice trialDivisors layout 39 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_278528 : BitSieve.Slice trialDivisors layout 39 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_294912 : BitSieve.Slice trialDivisors layout 39 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_311296 : BitSieve.Slice trialDivisors layout 39 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_327680 : BitSieve.Slice trialDivisors layout 39 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_344064 : BitSieve.Slice trialDivisors layout 39 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_360448 : BitSieve.Slice trialDivisors layout 39 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_376832 : BitSieve.Slice trialDivisors layout 39 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_393216 : BitSieve.Slice trialDivisors layout 39 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_409600 : BitSieve.Slice trialDivisors layout 39 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_425984 : BitSieve.Slice trialDivisors layout 39 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_442368 : BitSieve.Slice trialDivisors layout 39 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice39_458752 : BitSieve.Slice trialDivisors layout 39 458752 10333 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask39 : layout.CheckedRange 39 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 469085) (by decide +kernel) ((((slice39_0.append (slice39_16384.append slice39_32768)).append ((slice39_49152.append slice39_65536).append (slice39_81920.append slice39_98304))).append ((slice39_114688.append (slice39_131072.append slice39_147456)).append ((slice39_163840.append slice39_180224).append (slice39_196608.append slice39_212992)))).append (((slice39_229376.append (slice39_245760.append slice39_262144)).append ((slice39_278528.append slice39_294912).append (slice39_311296.append slice39_327680))).append (((slice39_344064.append slice39_360448).append (slice39_376832.append slice39_393216)).append ((slice39_409600.append slice39_425984).append (slice39_442368.append slice39_458752)))))

theorem windowRange32 : layout.CheckedRange 32 8 :=
  (((mask32.append mask33).append (mask34.append mask35)).append ((mask36.append mask37).append (mask38.append mask39)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart29
