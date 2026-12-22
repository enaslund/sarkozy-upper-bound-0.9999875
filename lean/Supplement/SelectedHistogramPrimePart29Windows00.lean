module

public import Supplement.SelectedHistogramPrimePart29Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart29

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice0_0 : BitSieve.Slice trialDivisors layout 0 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice0_16384 : BitSieve.Slice trialDivisors layout 0 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice0_32768 : BitSieve.Slice trialDivisors layout 0 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice0_49152 : BitSieve.Slice trialDivisors layout 0 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice0_65536 : BitSieve.Slice trialDivisors layout 0 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice0_81920 : BitSieve.Slice trialDivisors layout 0 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice0_98304 : BitSieve.Slice trialDivisors layout 0 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice0_114688 : BitSieve.Slice trialDivisors layout 0 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice0_131072 : BitSieve.Slice trialDivisors layout 0 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice0_147456 : BitSieve.Slice trialDivisors layout 0 147456 2472 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask0 : layout.CheckedRange 0 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 149928) (by decide +kernel) (((slice0_0.append slice0_16384).append (slice0_32768.append (slice0_49152.append slice0_65536))).append ((slice0_81920.append slice0_98304).append (slice0_114688.append (slice0_131072.append slice0_147456))))

private theorem slice1_0 : BitSieve.Slice trialDivisors layout 1 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_16384 : BitSieve.Slice trialDivisors layout 1 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_32768 : BitSieve.Slice trialDivisors layout 1 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_49152 : BitSieve.Slice trialDivisors layout 1 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_65536 : BitSieve.Slice trialDivisors layout 1 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_81920 : BitSieve.Slice trialDivisors layout 1 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_98304 : BitSieve.Slice trialDivisors layout 1 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_114688 : BitSieve.Slice trialDivisors layout 1 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_131072 : BitSieve.Slice trialDivisors layout 1 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_147456 : BitSieve.Slice trialDivisors layout 1 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_163840 : BitSieve.Slice trialDivisors layout 1 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_180224 : BitSieve.Slice trialDivisors layout 1 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_196608 : BitSieve.Slice trialDivisors layout 1 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_212992 : BitSieve.Slice trialDivisors layout 1 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_229376 : BitSieve.Slice trialDivisors layout 1 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_245760 : BitSieve.Slice trialDivisors layout 1 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_262144 : BitSieve.Slice trialDivisors layout 1 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_278528 : BitSieve.Slice trialDivisors layout 1 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_294912 : BitSieve.Slice trialDivisors layout 1 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_311296 : BitSieve.Slice trialDivisors layout 1 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_327680 : BitSieve.Slice trialDivisors layout 1 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_344064 : BitSieve.Slice trialDivisors layout 1 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_360448 : BitSieve.Slice trialDivisors layout 1 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_376832 : BitSieve.Slice trialDivisors layout 1 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_393216 : BitSieve.Slice trialDivisors layout 1 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_409600 : BitSieve.Slice trialDivisors layout 1 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_425984 : BitSieve.Slice trialDivisors layout 1 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice1_442368 : BitSieve.Slice trialDivisors layout 1 442368 9235 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask1 : layout.CheckedRange 1 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 451603) (by decide +kernel) ((((slice1_0.append (slice1_16384.append slice1_32768)).append ((slice1_49152.append slice1_65536).append (slice1_81920.append slice1_98304))).append ((slice1_114688.append (slice1_131072.append slice1_147456)).append ((slice1_163840.append slice1_180224).append (slice1_196608.append slice1_212992)))).append (((slice1_229376.append (slice1_245760.append slice1_262144)).append ((slice1_278528.append slice1_294912).append (slice1_311296.append slice1_327680))).append ((slice1_344064.append (slice1_360448.append slice1_376832)).append ((slice1_393216.append slice1_409600).append (slice1_425984.append slice1_442368)))))

private theorem slice2_0 : BitSieve.Slice trialDivisors layout 2 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_16384 : BitSieve.Slice trialDivisors layout 2 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_32768 : BitSieve.Slice trialDivisors layout 2 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_49152 : BitSieve.Slice trialDivisors layout 2 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_65536 : BitSieve.Slice trialDivisors layout 2 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_81920 : BitSieve.Slice trialDivisors layout 2 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_98304 : BitSieve.Slice trialDivisors layout 2 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_114688 : BitSieve.Slice trialDivisors layout 2 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_131072 : BitSieve.Slice trialDivisors layout 2 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_147456 : BitSieve.Slice trialDivisors layout 2 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_163840 : BitSieve.Slice trialDivisors layout 2 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_180224 : BitSieve.Slice trialDivisors layout 2 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_196608 : BitSieve.Slice trialDivisors layout 2 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_212992 : BitSieve.Slice trialDivisors layout 2 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_229376 : BitSieve.Slice trialDivisors layout 2 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_245760 : BitSieve.Slice trialDivisors layout 2 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_262144 : BitSieve.Slice trialDivisors layout 2 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_278528 : BitSieve.Slice trialDivisors layout 2 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_294912 : BitSieve.Slice trialDivisors layout 2 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_311296 : BitSieve.Slice trialDivisors layout 2 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_327680 : BitSieve.Slice trialDivisors layout 2 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_344064 : BitSieve.Slice trialDivisors layout 2 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_360448 : BitSieve.Slice trialDivisors layout 2 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_376832 : BitSieve.Slice trialDivisors layout 2 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_393216 : BitSieve.Slice trialDivisors layout 2 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_409600 : BitSieve.Slice trialDivisors layout 2 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_425984 : BitSieve.Slice trialDivisors layout 2 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice2_442368 : BitSieve.Slice trialDivisors layout 2 442368 9686 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask2 : layout.CheckedRange 2 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 452054) (by decide +kernel) ((((slice2_0.append (slice2_16384.append slice2_32768)).append ((slice2_49152.append slice2_65536).append (slice2_81920.append slice2_98304))).append ((slice2_114688.append (slice2_131072.append slice2_147456)).append ((slice2_163840.append slice2_180224).append (slice2_196608.append slice2_212992)))).append (((slice2_229376.append (slice2_245760.append slice2_262144)).append ((slice2_278528.append slice2_294912).append (slice2_311296.append slice2_327680))).append ((slice2_344064.append (slice2_360448.append slice2_376832)).append ((slice2_393216.append slice2_409600).append (slice2_425984.append slice2_442368)))))

private theorem slice3_0 : BitSieve.Slice trialDivisors layout 3 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_16384 : BitSieve.Slice trialDivisors layout 3 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_32768 : BitSieve.Slice trialDivisors layout 3 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_49152 : BitSieve.Slice trialDivisors layout 3 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_65536 : BitSieve.Slice trialDivisors layout 3 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_81920 : BitSieve.Slice trialDivisors layout 3 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_98304 : BitSieve.Slice trialDivisors layout 3 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_114688 : BitSieve.Slice trialDivisors layout 3 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_131072 : BitSieve.Slice trialDivisors layout 3 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_147456 : BitSieve.Slice trialDivisors layout 3 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_163840 : BitSieve.Slice trialDivisors layout 3 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_180224 : BitSieve.Slice trialDivisors layout 3 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_196608 : BitSieve.Slice trialDivisors layout 3 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_212992 : BitSieve.Slice trialDivisors layout 3 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_229376 : BitSieve.Slice trialDivisors layout 3 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_245760 : BitSieve.Slice trialDivisors layout 3 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_262144 : BitSieve.Slice trialDivisors layout 3 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_278528 : BitSieve.Slice trialDivisors layout 3 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_294912 : BitSieve.Slice trialDivisors layout 3 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_311296 : BitSieve.Slice trialDivisors layout 3 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_327680 : BitSieve.Slice trialDivisors layout 3 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_344064 : BitSieve.Slice trialDivisors layout 3 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_360448 : BitSieve.Slice trialDivisors layout 3 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_376832 : BitSieve.Slice trialDivisors layout 3 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_393216 : BitSieve.Slice trialDivisors layout 3 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_409600 : BitSieve.Slice trialDivisors layout 3 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_425984 : BitSieve.Slice trialDivisors layout 3 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice3_442368 : BitSieve.Slice trialDivisors layout 3 442368 10139 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask3 : layout.CheckedRange 3 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 452507) (by decide +kernel) ((((slice3_0.append (slice3_16384.append slice3_32768)).append ((slice3_49152.append slice3_65536).append (slice3_81920.append slice3_98304))).append ((slice3_114688.append (slice3_131072.append slice3_147456)).append ((slice3_163840.append slice3_180224).append (slice3_196608.append slice3_212992)))).append (((slice3_229376.append (slice3_245760.append slice3_262144)).append ((slice3_278528.append slice3_294912).append (slice3_311296.append slice3_327680))).append ((slice3_344064.append (slice3_360448.append slice3_376832)).append ((slice3_393216.append slice3_409600).append (slice3_425984.append slice3_442368)))))

private theorem slice4_0 : BitSieve.Slice trialDivisors layout 4 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_16384 : BitSieve.Slice trialDivisors layout 4 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_32768 : BitSieve.Slice trialDivisors layout 4 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_49152 : BitSieve.Slice trialDivisors layout 4 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_65536 : BitSieve.Slice trialDivisors layout 4 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_81920 : BitSieve.Slice trialDivisors layout 4 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_98304 : BitSieve.Slice trialDivisors layout 4 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_114688 : BitSieve.Slice trialDivisors layout 4 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_131072 : BitSieve.Slice trialDivisors layout 4 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_147456 : BitSieve.Slice trialDivisors layout 4 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_163840 : BitSieve.Slice trialDivisors layout 4 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_180224 : BitSieve.Slice trialDivisors layout 4 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_196608 : BitSieve.Slice trialDivisors layout 4 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_212992 : BitSieve.Slice trialDivisors layout 4 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_229376 : BitSieve.Slice trialDivisors layout 4 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_245760 : BitSieve.Slice trialDivisors layout 4 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_262144 : BitSieve.Slice trialDivisors layout 4 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_278528 : BitSieve.Slice trialDivisors layout 4 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_294912 : BitSieve.Slice trialDivisors layout 4 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_311296 : BitSieve.Slice trialDivisors layout 4 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_327680 : BitSieve.Slice trialDivisors layout 4 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_344064 : BitSieve.Slice trialDivisors layout 4 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_360448 : BitSieve.Slice trialDivisors layout 4 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_376832 : BitSieve.Slice trialDivisors layout 4 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_393216 : BitSieve.Slice trialDivisors layout 4 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_409600 : BitSieve.Slice trialDivisors layout 4 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_425984 : BitSieve.Slice trialDivisors layout 4 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice4_442368 : BitSieve.Slice trialDivisors layout 4 442368 10591 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask4 : layout.CheckedRange 4 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 452959) (by decide +kernel) ((((slice4_0.append (slice4_16384.append slice4_32768)).append ((slice4_49152.append slice4_65536).append (slice4_81920.append slice4_98304))).append ((slice4_114688.append (slice4_131072.append slice4_147456)).append ((slice4_163840.append slice4_180224).append (slice4_196608.append slice4_212992)))).append (((slice4_229376.append (slice4_245760.append slice4_262144)).append ((slice4_278528.append slice4_294912).append (slice4_311296.append slice4_327680))).append ((slice4_344064.append (slice4_360448.append slice4_376832)).append ((slice4_393216.append slice4_409600).append (slice4_425984.append slice4_442368)))))

private theorem slice5_0 : BitSieve.Slice trialDivisors layout 5 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_16384 : BitSieve.Slice trialDivisors layout 5 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_32768 : BitSieve.Slice trialDivisors layout 5 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_49152 : BitSieve.Slice trialDivisors layout 5 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_65536 : BitSieve.Slice trialDivisors layout 5 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_81920 : BitSieve.Slice trialDivisors layout 5 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_98304 : BitSieve.Slice trialDivisors layout 5 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_114688 : BitSieve.Slice trialDivisors layout 5 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_131072 : BitSieve.Slice trialDivisors layout 5 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_147456 : BitSieve.Slice trialDivisors layout 5 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_163840 : BitSieve.Slice trialDivisors layout 5 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_180224 : BitSieve.Slice trialDivisors layout 5 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_196608 : BitSieve.Slice trialDivisors layout 5 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_212992 : BitSieve.Slice trialDivisors layout 5 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_229376 : BitSieve.Slice trialDivisors layout 5 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_245760 : BitSieve.Slice trialDivisors layout 5 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_262144 : BitSieve.Slice trialDivisors layout 5 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_278528 : BitSieve.Slice trialDivisors layout 5 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_294912 : BitSieve.Slice trialDivisors layout 5 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_311296 : BitSieve.Slice trialDivisors layout 5 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_327680 : BitSieve.Slice trialDivisors layout 5 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_344064 : BitSieve.Slice trialDivisors layout 5 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_360448 : BitSieve.Slice trialDivisors layout 5 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_376832 : BitSieve.Slice trialDivisors layout 5 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_393216 : BitSieve.Slice trialDivisors layout 5 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_409600 : BitSieve.Slice trialDivisors layout 5 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_425984 : BitSieve.Slice trialDivisors layout 5 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice5_442368 : BitSieve.Slice trialDivisors layout 5 442368 11044 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask5 : layout.CheckedRange 5 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 453412) (by decide +kernel) ((((slice5_0.append (slice5_16384.append slice5_32768)).append ((slice5_49152.append slice5_65536).append (slice5_81920.append slice5_98304))).append ((slice5_114688.append (slice5_131072.append slice5_147456)).append ((slice5_163840.append slice5_180224).append (slice5_196608.append slice5_212992)))).append (((slice5_229376.append (slice5_245760.append slice5_262144)).append ((slice5_278528.append slice5_294912).append (slice5_311296.append slice5_327680))).append ((slice5_344064.append (slice5_360448.append slice5_376832)).append ((slice5_393216.append slice5_409600).append (slice5_425984.append slice5_442368)))))

private theorem slice6_0 : BitSieve.Slice trialDivisors layout 6 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_16384 : BitSieve.Slice trialDivisors layout 6 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_32768 : BitSieve.Slice trialDivisors layout 6 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_49152 : BitSieve.Slice trialDivisors layout 6 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_65536 : BitSieve.Slice trialDivisors layout 6 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_81920 : BitSieve.Slice trialDivisors layout 6 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_98304 : BitSieve.Slice trialDivisors layout 6 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_114688 : BitSieve.Slice trialDivisors layout 6 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_131072 : BitSieve.Slice trialDivisors layout 6 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_147456 : BitSieve.Slice trialDivisors layout 6 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_163840 : BitSieve.Slice trialDivisors layout 6 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_180224 : BitSieve.Slice trialDivisors layout 6 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_196608 : BitSieve.Slice trialDivisors layout 6 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_212992 : BitSieve.Slice trialDivisors layout 6 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_229376 : BitSieve.Slice trialDivisors layout 6 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_245760 : BitSieve.Slice trialDivisors layout 6 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_262144 : BitSieve.Slice trialDivisors layout 6 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_278528 : BitSieve.Slice trialDivisors layout 6 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_294912 : BitSieve.Slice trialDivisors layout 6 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_311296 : BitSieve.Slice trialDivisors layout 6 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_327680 : BitSieve.Slice trialDivisors layout 6 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_344064 : BitSieve.Slice trialDivisors layout 6 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_360448 : BitSieve.Slice trialDivisors layout 6 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_376832 : BitSieve.Slice trialDivisors layout 6 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_393216 : BitSieve.Slice trialDivisors layout 6 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_409600 : BitSieve.Slice trialDivisors layout 6 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_425984 : BitSieve.Slice trialDivisors layout 6 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice6_442368 : BitSieve.Slice trialDivisors layout 6 442368 11497 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask6 : layout.CheckedRange 6 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 453865) (by decide +kernel) ((((slice6_0.append (slice6_16384.append slice6_32768)).append ((slice6_49152.append slice6_65536).append (slice6_81920.append slice6_98304))).append ((slice6_114688.append (slice6_131072.append slice6_147456)).append ((slice6_163840.append slice6_180224).append (slice6_196608.append slice6_212992)))).append (((slice6_229376.append (slice6_245760.append slice6_262144)).append ((slice6_278528.append slice6_294912).append (slice6_311296.append slice6_327680))).append ((slice6_344064.append (slice6_360448.append slice6_376832)).append ((slice6_393216.append slice6_409600).append (slice6_425984.append slice6_442368)))))

private theorem slice7_0 : BitSieve.Slice trialDivisors layout 7 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_16384 : BitSieve.Slice trialDivisors layout 7 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_32768 : BitSieve.Slice trialDivisors layout 7 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_49152 : BitSieve.Slice trialDivisors layout 7 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_65536 : BitSieve.Slice trialDivisors layout 7 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_81920 : BitSieve.Slice trialDivisors layout 7 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_98304 : BitSieve.Slice trialDivisors layout 7 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_114688 : BitSieve.Slice trialDivisors layout 7 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_131072 : BitSieve.Slice trialDivisors layout 7 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_147456 : BitSieve.Slice trialDivisors layout 7 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_163840 : BitSieve.Slice trialDivisors layout 7 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_180224 : BitSieve.Slice trialDivisors layout 7 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_196608 : BitSieve.Slice trialDivisors layout 7 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_212992 : BitSieve.Slice trialDivisors layout 7 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_229376 : BitSieve.Slice trialDivisors layout 7 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_245760 : BitSieve.Slice trialDivisors layout 7 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_262144 : BitSieve.Slice trialDivisors layout 7 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_278528 : BitSieve.Slice trialDivisors layout 7 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_294912 : BitSieve.Slice trialDivisors layout 7 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_311296 : BitSieve.Slice trialDivisors layout 7 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_327680 : BitSieve.Slice trialDivisors layout 7 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_344064 : BitSieve.Slice trialDivisors layout 7 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_360448 : BitSieve.Slice trialDivisors layout 7 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_376832 : BitSieve.Slice trialDivisors layout 7 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_393216 : BitSieve.Slice trialDivisors layout 7 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_409600 : BitSieve.Slice trialDivisors layout 7 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_425984 : BitSieve.Slice trialDivisors layout 7 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice7_442368 : BitSieve.Slice trialDivisors layout 7 442368 11952 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask7 : layout.CheckedRange 7 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 454320) (by decide +kernel) ((((slice7_0.append (slice7_16384.append slice7_32768)).append ((slice7_49152.append slice7_65536).append (slice7_81920.append slice7_98304))).append ((slice7_114688.append (slice7_131072.append slice7_147456)).append ((slice7_163840.append slice7_180224).append (slice7_196608.append slice7_212992)))).append (((slice7_229376.append (slice7_245760.append slice7_262144)).append ((slice7_278528.append slice7_294912).append (slice7_311296.append slice7_327680))).append ((slice7_344064.append (slice7_360448.append slice7_376832)).append ((slice7_393216.append slice7_409600).append (slice7_425984.append slice7_442368)))))

theorem windowRange0 : layout.CheckedRange 0 8 :=
  (((mask0.append mask1).append (mask2.append mask3)).append ((mask4.append mask5).append (mask6.append mask7)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart29
