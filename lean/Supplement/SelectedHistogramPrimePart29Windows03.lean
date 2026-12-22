module

public import Supplement.SelectedHistogramPrimePart29Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart29

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice24_0 : BitSieve.Slice trialDivisors layout 24 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_16384 : BitSieve.Slice trialDivisors layout 24 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_32768 : BitSieve.Slice trialDivisors layout 24 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_49152 : BitSieve.Slice trialDivisors layout 24 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_65536 : BitSieve.Slice trialDivisors layout 24 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_81920 : BitSieve.Slice trialDivisors layout 24 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_98304 : BitSieve.Slice trialDivisors layout 24 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_114688 : BitSieve.Slice trialDivisors layout 24 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_131072 : BitSieve.Slice trialDivisors layout 24 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_147456 : BitSieve.Slice trialDivisors layout 24 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_163840 : BitSieve.Slice trialDivisors layout 24 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_180224 : BitSieve.Slice trialDivisors layout 24 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_196608 : BitSieve.Slice trialDivisors layout 24 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_212992 : BitSieve.Slice trialDivisors layout 24 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_229376 : BitSieve.Slice trialDivisors layout 24 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_245760 : BitSieve.Slice trialDivisors layout 24 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_262144 : BitSieve.Slice trialDivisors layout 24 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_278528 : BitSieve.Slice trialDivisors layout 24 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_294912 : BitSieve.Slice trialDivisors layout 24 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_311296 : BitSieve.Slice trialDivisors layout 24 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_327680 : BitSieve.Slice trialDivisors layout 24 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_344064 : BitSieve.Slice trialDivisors layout 24 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_360448 : BitSieve.Slice trialDivisors layout 24 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_376832 : BitSieve.Slice trialDivisors layout 24 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_393216 : BitSieve.Slice trialDivisors layout 24 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_409600 : BitSieve.Slice trialDivisors layout 24 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_425984 : BitSieve.Slice trialDivisors layout 24 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_442368 : BitSieve.Slice trialDivisors layout 24 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice24_458752 : BitSieve.Slice trialDivisors layout 24 458752 3353 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask24 : layout.CheckedRange 24 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 462105) (by decide +kernel) ((((slice24_0.append (slice24_16384.append slice24_32768)).append ((slice24_49152.append slice24_65536).append (slice24_81920.append slice24_98304))).append ((slice24_114688.append (slice24_131072.append slice24_147456)).append ((slice24_163840.append slice24_180224).append (slice24_196608.append slice24_212992)))).append (((slice24_229376.append (slice24_245760.append slice24_262144)).append ((slice24_278528.append slice24_294912).append (slice24_311296.append slice24_327680))).append (((slice24_344064.append slice24_360448).append (slice24_376832.append slice24_393216)).append ((slice24_409600.append slice24_425984).append (slice24_442368.append slice24_458752)))))

private theorem slice25_0 : BitSieve.Slice trialDivisors layout 25 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_16384 : BitSieve.Slice trialDivisors layout 25 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_32768 : BitSieve.Slice trialDivisors layout 25 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_49152 : BitSieve.Slice trialDivisors layout 25 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_65536 : BitSieve.Slice trialDivisors layout 25 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_81920 : BitSieve.Slice trialDivisors layout 25 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_98304 : BitSieve.Slice trialDivisors layout 25 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_114688 : BitSieve.Slice trialDivisors layout 25 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_131072 : BitSieve.Slice trialDivisors layout 25 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_147456 : BitSieve.Slice trialDivisors layout 25 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_163840 : BitSieve.Slice trialDivisors layout 25 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_180224 : BitSieve.Slice trialDivisors layout 25 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_196608 : BitSieve.Slice trialDivisors layout 25 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_212992 : BitSieve.Slice trialDivisors layout 25 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_229376 : BitSieve.Slice trialDivisors layout 25 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_245760 : BitSieve.Slice trialDivisors layout 25 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_262144 : BitSieve.Slice trialDivisors layout 25 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_278528 : BitSieve.Slice trialDivisors layout 25 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_294912 : BitSieve.Slice trialDivisors layout 25 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_311296 : BitSieve.Slice trialDivisors layout 25 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_327680 : BitSieve.Slice trialDivisors layout 25 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_344064 : BitSieve.Slice trialDivisors layout 25 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_360448 : BitSieve.Slice trialDivisors layout 25 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_376832 : BitSieve.Slice trialDivisors layout 25 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_393216 : BitSieve.Slice trialDivisors layout 25 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_409600 : BitSieve.Slice trialDivisors layout 25 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_425984 : BitSieve.Slice trialDivisors layout 25 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_442368 : BitSieve.Slice trialDivisors layout 25 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice25_458752 : BitSieve.Slice trialDivisors layout 25 458752 3815 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask25 : layout.CheckedRange 25 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 462567) (by decide +kernel) ((((slice25_0.append (slice25_16384.append slice25_32768)).append ((slice25_49152.append slice25_65536).append (slice25_81920.append slice25_98304))).append ((slice25_114688.append (slice25_131072.append slice25_147456)).append ((slice25_163840.append slice25_180224).append (slice25_196608.append slice25_212992)))).append (((slice25_229376.append (slice25_245760.append slice25_262144)).append ((slice25_278528.append slice25_294912).append (slice25_311296.append slice25_327680))).append (((slice25_344064.append slice25_360448).append (slice25_376832.append slice25_393216)).append ((slice25_409600.append slice25_425984).append (slice25_442368.append slice25_458752)))))

private theorem slice26_0 : BitSieve.Slice trialDivisors layout 26 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_16384 : BitSieve.Slice trialDivisors layout 26 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_32768 : BitSieve.Slice trialDivisors layout 26 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_49152 : BitSieve.Slice trialDivisors layout 26 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_65536 : BitSieve.Slice trialDivisors layout 26 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_81920 : BitSieve.Slice trialDivisors layout 26 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_98304 : BitSieve.Slice trialDivisors layout 26 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_114688 : BitSieve.Slice trialDivisors layout 26 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_131072 : BitSieve.Slice trialDivisors layout 26 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_147456 : BitSieve.Slice trialDivisors layout 26 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_163840 : BitSieve.Slice trialDivisors layout 26 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_180224 : BitSieve.Slice trialDivisors layout 26 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_196608 : BitSieve.Slice trialDivisors layout 26 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_212992 : BitSieve.Slice trialDivisors layout 26 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_229376 : BitSieve.Slice trialDivisors layout 26 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_245760 : BitSieve.Slice trialDivisors layout 26 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_262144 : BitSieve.Slice trialDivisors layout 26 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_278528 : BitSieve.Slice trialDivisors layout 26 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_294912 : BitSieve.Slice trialDivisors layout 26 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_311296 : BitSieve.Slice trialDivisors layout 26 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_327680 : BitSieve.Slice trialDivisors layout 26 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_344064 : BitSieve.Slice trialDivisors layout 26 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_360448 : BitSieve.Slice trialDivisors layout 26 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_376832 : BitSieve.Slice trialDivisors layout 26 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_393216 : BitSieve.Slice trialDivisors layout 26 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_409600 : BitSieve.Slice trialDivisors layout 26 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_425984 : BitSieve.Slice trialDivisors layout 26 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_442368 : BitSieve.Slice trialDivisors layout 26 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice26_458752 : BitSieve.Slice trialDivisors layout 26 458752 4277 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask26 : layout.CheckedRange 26 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 463029) (by decide +kernel) ((((slice26_0.append (slice26_16384.append slice26_32768)).append ((slice26_49152.append slice26_65536).append (slice26_81920.append slice26_98304))).append ((slice26_114688.append (slice26_131072.append slice26_147456)).append ((slice26_163840.append slice26_180224).append (slice26_196608.append slice26_212992)))).append (((slice26_229376.append (slice26_245760.append slice26_262144)).append ((slice26_278528.append slice26_294912).append (slice26_311296.append slice26_327680))).append (((slice26_344064.append slice26_360448).append (slice26_376832.append slice26_393216)).append ((slice26_409600.append slice26_425984).append (slice26_442368.append slice26_458752)))))

private theorem slice27_0 : BitSieve.Slice trialDivisors layout 27 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_16384 : BitSieve.Slice trialDivisors layout 27 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_32768 : BitSieve.Slice trialDivisors layout 27 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_49152 : BitSieve.Slice trialDivisors layout 27 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_65536 : BitSieve.Slice trialDivisors layout 27 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_81920 : BitSieve.Slice trialDivisors layout 27 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_98304 : BitSieve.Slice trialDivisors layout 27 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_114688 : BitSieve.Slice trialDivisors layout 27 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_131072 : BitSieve.Slice trialDivisors layout 27 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_147456 : BitSieve.Slice trialDivisors layout 27 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_163840 : BitSieve.Slice trialDivisors layout 27 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_180224 : BitSieve.Slice trialDivisors layout 27 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_196608 : BitSieve.Slice trialDivisors layout 27 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_212992 : BitSieve.Slice trialDivisors layout 27 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_229376 : BitSieve.Slice trialDivisors layout 27 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_245760 : BitSieve.Slice trialDivisors layout 27 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_262144 : BitSieve.Slice trialDivisors layout 27 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_278528 : BitSieve.Slice trialDivisors layout 27 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_294912 : BitSieve.Slice trialDivisors layout 27 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_311296 : BitSieve.Slice trialDivisors layout 27 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_327680 : BitSieve.Slice trialDivisors layout 27 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_344064 : BitSieve.Slice trialDivisors layout 27 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_360448 : BitSieve.Slice trialDivisors layout 27 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_376832 : BitSieve.Slice trialDivisors layout 27 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_393216 : BitSieve.Slice trialDivisors layout 27 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_409600 : BitSieve.Slice trialDivisors layout 27 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_425984 : BitSieve.Slice trialDivisors layout 27 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_442368 : BitSieve.Slice trialDivisors layout 27 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice27_458752 : BitSieve.Slice trialDivisors layout 27 458752 4741 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask27 : layout.CheckedRange 27 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 463493) (by decide +kernel) ((((slice27_0.append (slice27_16384.append slice27_32768)).append ((slice27_49152.append slice27_65536).append (slice27_81920.append slice27_98304))).append ((slice27_114688.append (slice27_131072.append slice27_147456)).append ((slice27_163840.append slice27_180224).append (slice27_196608.append slice27_212992)))).append (((slice27_229376.append (slice27_245760.append slice27_262144)).append ((slice27_278528.append slice27_294912).append (slice27_311296.append slice27_327680))).append (((slice27_344064.append slice27_360448).append (slice27_376832.append slice27_393216)).append ((slice27_409600.append slice27_425984).append (slice27_442368.append slice27_458752)))))

private theorem slice28_0 : BitSieve.Slice trialDivisors layout 28 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_16384 : BitSieve.Slice trialDivisors layout 28 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_32768 : BitSieve.Slice trialDivisors layout 28 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_49152 : BitSieve.Slice trialDivisors layout 28 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_65536 : BitSieve.Slice trialDivisors layout 28 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_81920 : BitSieve.Slice trialDivisors layout 28 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_98304 : BitSieve.Slice trialDivisors layout 28 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_114688 : BitSieve.Slice trialDivisors layout 28 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_131072 : BitSieve.Slice trialDivisors layout 28 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_147456 : BitSieve.Slice trialDivisors layout 28 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_163840 : BitSieve.Slice trialDivisors layout 28 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_180224 : BitSieve.Slice trialDivisors layout 28 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_196608 : BitSieve.Slice trialDivisors layout 28 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_212992 : BitSieve.Slice trialDivisors layout 28 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_229376 : BitSieve.Slice trialDivisors layout 28 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_245760 : BitSieve.Slice trialDivisors layout 28 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_262144 : BitSieve.Slice trialDivisors layout 28 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_278528 : BitSieve.Slice trialDivisors layout 28 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_294912 : BitSieve.Slice trialDivisors layout 28 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_311296 : BitSieve.Slice trialDivisors layout 28 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_327680 : BitSieve.Slice trialDivisors layout 28 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_344064 : BitSieve.Slice trialDivisors layout 28 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_360448 : BitSieve.Slice trialDivisors layout 28 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_376832 : BitSieve.Slice trialDivisors layout 28 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_393216 : BitSieve.Slice trialDivisors layout 28 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_409600 : BitSieve.Slice trialDivisors layout 28 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_425984 : BitSieve.Slice trialDivisors layout 28 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_442368 : BitSieve.Slice trialDivisors layout 28 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice28_458752 : BitSieve.Slice trialDivisors layout 28 458752 5204 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask28 : layout.CheckedRange 28 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 463956) (by decide +kernel) ((((slice28_0.append (slice28_16384.append slice28_32768)).append ((slice28_49152.append slice28_65536).append (slice28_81920.append slice28_98304))).append ((slice28_114688.append (slice28_131072.append slice28_147456)).append ((slice28_163840.append slice28_180224).append (slice28_196608.append slice28_212992)))).append (((slice28_229376.append (slice28_245760.append slice28_262144)).append ((slice28_278528.append slice28_294912).append (slice28_311296.append slice28_327680))).append (((slice28_344064.append slice28_360448).append (slice28_376832.append slice28_393216)).append ((slice28_409600.append slice28_425984).append (slice28_442368.append slice28_458752)))))

private theorem slice29_0 : BitSieve.Slice trialDivisors layout 29 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_16384 : BitSieve.Slice trialDivisors layout 29 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_32768 : BitSieve.Slice trialDivisors layout 29 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_49152 : BitSieve.Slice trialDivisors layout 29 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_65536 : BitSieve.Slice trialDivisors layout 29 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_81920 : BitSieve.Slice trialDivisors layout 29 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_98304 : BitSieve.Slice trialDivisors layout 29 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_114688 : BitSieve.Slice trialDivisors layout 29 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_131072 : BitSieve.Slice trialDivisors layout 29 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_147456 : BitSieve.Slice trialDivisors layout 29 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_163840 : BitSieve.Slice trialDivisors layout 29 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_180224 : BitSieve.Slice trialDivisors layout 29 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_196608 : BitSieve.Slice trialDivisors layout 29 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_212992 : BitSieve.Slice trialDivisors layout 29 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_229376 : BitSieve.Slice trialDivisors layout 29 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_245760 : BitSieve.Slice trialDivisors layout 29 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_262144 : BitSieve.Slice trialDivisors layout 29 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_278528 : BitSieve.Slice trialDivisors layout 29 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_294912 : BitSieve.Slice trialDivisors layout 29 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_311296 : BitSieve.Slice trialDivisors layout 29 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_327680 : BitSieve.Slice trialDivisors layout 29 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_344064 : BitSieve.Slice trialDivisors layout 29 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_360448 : BitSieve.Slice trialDivisors layout 29 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_376832 : BitSieve.Slice trialDivisors layout 29 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_393216 : BitSieve.Slice trialDivisors layout 29 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_409600 : BitSieve.Slice trialDivisors layout 29 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_425984 : BitSieve.Slice trialDivisors layout 29 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_442368 : BitSieve.Slice trialDivisors layout 29 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice29_458752 : BitSieve.Slice trialDivisors layout 29 458752 5668 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask29 : layout.CheckedRange 29 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 464420) (by decide +kernel) ((((slice29_0.append (slice29_16384.append slice29_32768)).append ((slice29_49152.append slice29_65536).append (slice29_81920.append slice29_98304))).append ((slice29_114688.append (slice29_131072.append slice29_147456)).append ((slice29_163840.append slice29_180224).append (slice29_196608.append slice29_212992)))).append (((slice29_229376.append (slice29_245760.append slice29_262144)).append ((slice29_278528.append slice29_294912).append (slice29_311296.append slice29_327680))).append (((slice29_344064.append slice29_360448).append (slice29_376832.append slice29_393216)).append ((slice29_409600.append slice29_425984).append (slice29_442368.append slice29_458752)))))

private theorem slice30_0 : BitSieve.Slice trialDivisors layout 30 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_16384 : BitSieve.Slice trialDivisors layout 30 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_32768 : BitSieve.Slice trialDivisors layout 30 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_49152 : BitSieve.Slice trialDivisors layout 30 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_65536 : BitSieve.Slice trialDivisors layout 30 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_81920 : BitSieve.Slice trialDivisors layout 30 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_98304 : BitSieve.Slice trialDivisors layout 30 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_114688 : BitSieve.Slice trialDivisors layout 30 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_131072 : BitSieve.Slice trialDivisors layout 30 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_147456 : BitSieve.Slice trialDivisors layout 30 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_163840 : BitSieve.Slice trialDivisors layout 30 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_180224 : BitSieve.Slice trialDivisors layout 30 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_196608 : BitSieve.Slice trialDivisors layout 30 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_212992 : BitSieve.Slice trialDivisors layout 30 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_229376 : BitSieve.Slice trialDivisors layout 30 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_245760 : BitSieve.Slice trialDivisors layout 30 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_262144 : BitSieve.Slice trialDivisors layout 30 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_278528 : BitSieve.Slice trialDivisors layout 30 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_294912 : BitSieve.Slice trialDivisors layout 30 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_311296 : BitSieve.Slice trialDivisors layout 30 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_327680 : BitSieve.Slice trialDivisors layout 30 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_344064 : BitSieve.Slice trialDivisors layout 30 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_360448 : BitSieve.Slice trialDivisors layout 30 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_376832 : BitSieve.Slice trialDivisors layout 30 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_393216 : BitSieve.Slice trialDivisors layout 30 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_409600 : BitSieve.Slice trialDivisors layout 30 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_425984 : BitSieve.Slice trialDivisors layout 30 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_442368 : BitSieve.Slice trialDivisors layout 30 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice30_458752 : BitSieve.Slice trialDivisors layout 30 458752 6132 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask30 : layout.CheckedRange 30 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 464884) (by decide +kernel) ((((slice30_0.append (slice30_16384.append slice30_32768)).append ((slice30_49152.append slice30_65536).append (slice30_81920.append slice30_98304))).append ((slice30_114688.append (slice30_131072.append slice30_147456)).append ((slice30_163840.append slice30_180224).append (slice30_196608.append slice30_212992)))).append (((slice30_229376.append (slice30_245760.append slice30_262144)).append ((slice30_278528.append slice30_294912).append (slice30_311296.append slice30_327680))).append (((slice30_344064.append slice30_360448).append (slice30_376832.append slice30_393216)).append ((slice30_409600.append slice30_425984).append (slice30_442368.append slice30_458752)))))

private theorem slice31_0 : BitSieve.Slice trialDivisors layout 31 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_16384 : BitSieve.Slice trialDivisors layout 31 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_32768 : BitSieve.Slice trialDivisors layout 31 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_49152 : BitSieve.Slice trialDivisors layout 31 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_65536 : BitSieve.Slice trialDivisors layout 31 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_81920 : BitSieve.Slice trialDivisors layout 31 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_98304 : BitSieve.Slice trialDivisors layout 31 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_114688 : BitSieve.Slice trialDivisors layout 31 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_131072 : BitSieve.Slice trialDivisors layout 31 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_147456 : BitSieve.Slice trialDivisors layout 31 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_163840 : BitSieve.Slice trialDivisors layout 31 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_180224 : BitSieve.Slice trialDivisors layout 31 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_196608 : BitSieve.Slice trialDivisors layout 31 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_212992 : BitSieve.Slice trialDivisors layout 31 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_229376 : BitSieve.Slice trialDivisors layout 31 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_245760 : BitSieve.Slice trialDivisors layout 31 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_262144 : BitSieve.Slice trialDivisors layout 31 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_278528 : BitSieve.Slice trialDivisors layout 31 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_294912 : BitSieve.Slice trialDivisors layout 31 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_311296 : BitSieve.Slice trialDivisors layout 31 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_327680 : BitSieve.Slice trialDivisors layout 31 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_344064 : BitSieve.Slice trialDivisors layout 31 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_360448 : BitSieve.Slice trialDivisors layout 31 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_376832 : BitSieve.Slice trialDivisors layout 31 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_393216 : BitSieve.Slice trialDivisors layout 31 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_409600 : BitSieve.Slice trialDivisors layout 31 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_425984 : BitSieve.Slice trialDivisors layout 31 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_442368 : BitSieve.Slice trialDivisors layout 31 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice31_458752 : BitSieve.Slice trialDivisors layout 31 458752 6598 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask31 : layout.CheckedRange 31 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 465350) (by decide +kernel) ((((slice31_0.append (slice31_16384.append slice31_32768)).append ((slice31_49152.append slice31_65536).append (slice31_81920.append slice31_98304))).append ((slice31_114688.append (slice31_131072.append slice31_147456)).append ((slice31_163840.append slice31_180224).append (slice31_196608.append slice31_212992)))).append (((slice31_229376.append (slice31_245760.append slice31_262144)).append ((slice31_278528.append slice31_294912).append (slice31_311296.append slice31_327680))).append (((slice31_344064.append slice31_360448).append (slice31_376832.append slice31_393216)).append ((slice31_409600.append slice31_425984).append (slice31_442368.append slice31_458752)))))

theorem windowRange24 : layout.CheckedRange 24 8 :=
  (((mask24.append mask25).append (mask26.append mask27)).append ((mask28.append mask29).append (mask30.append mask31)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart29
