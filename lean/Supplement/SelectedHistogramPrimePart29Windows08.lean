module

public import Supplement.SelectedHistogramPrimePart29Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart29

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice64_0 : BitSieve.Slice trialDivisors layout 64 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_16384 : BitSieve.Slice trialDivisors layout 64 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_32768 : BitSieve.Slice trialDivisors layout 64 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_49152 : BitSieve.Slice trialDivisors layout 64 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_65536 : BitSieve.Slice trialDivisors layout 64 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_81920 : BitSieve.Slice trialDivisors layout 64 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_98304 : BitSieve.Slice trialDivisors layout 64 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_114688 : BitSieve.Slice trialDivisors layout 64 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_131072 : BitSieve.Slice trialDivisors layout 64 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_147456 : BitSieve.Slice trialDivisors layout 64 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_163840 : BitSieve.Slice trialDivisors layout 64 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_180224 : BitSieve.Slice trialDivisors layout 64 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_196608 : BitSieve.Slice trialDivisors layout 64 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_212992 : BitSieve.Slice trialDivisors layout 64 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_229376 : BitSieve.Slice trialDivisors layout 64 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_245760 : BitSieve.Slice trialDivisors layout 64 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_262144 : BitSieve.Slice trialDivisors layout 64 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_278528 : BitSieve.Slice trialDivisors layout 64 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_294912 : BitSieve.Slice trialDivisors layout 64 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_311296 : BitSieve.Slice trialDivisors layout 64 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_327680 : BitSieve.Slice trialDivisors layout 64 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_344064 : BitSieve.Slice trialDivisors layout 64 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_360448 : BitSieve.Slice trialDivisors layout 64 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_376832 : BitSieve.Slice trialDivisors layout 64 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_393216 : BitSieve.Slice trialDivisors layout 64 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_409600 : BitSieve.Slice trialDivisors layout 64 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_425984 : BitSieve.Slice trialDivisors layout 64 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_442368 : BitSieve.Slice trialDivisors layout 64 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_458752 : BitSieve.Slice trialDivisors layout 64 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice64_475136 : BitSieve.Slice trialDivisors layout 64 475136 5818 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask64 : layout.CheckedRange 64 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 480954) (by decide +kernel) ((((slice64_0.append (slice64_16384.append slice64_32768)).append ((slice64_49152.append slice64_65536).append (slice64_81920.append slice64_98304))).append (((slice64_114688.append slice64_131072).append (slice64_147456.append slice64_163840)).append ((slice64_180224.append slice64_196608).append (slice64_212992.append slice64_229376)))).append (((slice64_245760.append (slice64_262144.append slice64_278528)).append ((slice64_294912.append slice64_311296).append (slice64_327680.append slice64_344064))).append (((slice64_360448.append slice64_376832).append (slice64_393216.append slice64_409600)).append ((slice64_425984.append slice64_442368).append (slice64_458752.append slice64_475136)))))

private theorem slice65_0 : BitSieve.Slice trialDivisors layout 65 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_16384 : BitSieve.Slice trialDivisors layout 65 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_32768 : BitSieve.Slice trialDivisors layout 65 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_49152 : BitSieve.Slice trialDivisors layout 65 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_65536 : BitSieve.Slice trialDivisors layout 65 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_81920 : BitSieve.Slice trialDivisors layout 65 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_98304 : BitSieve.Slice trialDivisors layout 65 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_114688 : BitSieve.Slice trialDivisors layout 65 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_131072 : BitSieve.Slice trialDivisors layout 65 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_147456 : BitSieve.Slice trialDivisors layout 65 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_163840 : BitSieve.Slice trialDivisors layout 65 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_180224 : BitSieve.Slice trialDivisors layout 65 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_196608 : BitSieve.Slice trialDivisors layout 65 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_212992 : BitSieve.Slice trialDivisors layout 65 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_229376 : BitSieve.Slice trialDivisors layout 65 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_245760 : BitSieve.Slice trialDivisors layout 65 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_262144 : BitSieve.Slice trialDivisors layout 65 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_278528 : BitSieve.Slice trialDivisors layout 65 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_294912 : BitSieve.Slice trialDivisors layout 65 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_311296 : BitSieve.Slice trialDivisors layout 65 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_327680 : BitSieve.Slice trialDivisors layout 65 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_344064 : BitSieve.Slice trialDivisors layout 65 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_360448 : BitSieve.Slice trialDivisors layout 65 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_376832 : BitSieve.Slice trialDivisors layout 65 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_393216 : BitSieve.Slice trialDivisors layout 65 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_409600 : BitSieve.Slice trialDivisors layout 65 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_425984 : BitSieve.Slice trialDivisors layout 65 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_442368 : BitSieve.Slice trialDivisors layout 65 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_458752 : BitSieve.Slice trialDivisors layout 65 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice65_475136 : BitSieve.Slice trialDivisors layout 65 475136 6299 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask65 : layout.CheckedRange 65 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 481435) (by decide +kernel) ((((slice65_0.append (slice65_16384.append slice65_32768)).append ((slice65_49152.append slice65_65536).append (slice65_81920.append slice65_98304))).append (((slice65_114688.append slice65_131072).append (slice65_147456.append slice65_163840)).append ((slice65_180224.append slice65_196608).append (slice65_212992.append slice65_229376)))).append (((slice65_245760.append (slice65_262144.append slice65_278528)).append ((slice65_294912.append slice65_311296).append (slice65_327680.append slice65_344064))).append (((slice65_360448.append slice65_376832).append (slice65_393216.append slice65_409600)).append ((slice65_425984.append slice65_442368).append (slice65_458752.append slice65_475136)))))

private theorem slice66_0 : BitSieve.Slice trialDivisors layout 66 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_16384 : BitSieve.Slice trialDivisors layout 66 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_32768 : BitSieve.Slice trialDivisors layout 66 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_49152 : BitSieve.Slice trialDivisors layout 66 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_65536 : BitSieve.Slice trialDivisors layout 66 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_81920 : BitSieve.Slice trialDivisors layout 66 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_98304 : BitSieve.Slice trialDivisors layout 66 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_114688 : BitSieve.Slice trialDivisors layout 66 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_131072 : BitSieve.Slice trialDivisors layout 66 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_147456 : BitSieve.Slice trialDivisors layout 66 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_163840 : BitSieve.Slice trialDivisors layout 66 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_180224 : BitSieve.Slice trialDivisors layout 66 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_196608 : BitSieve.Slice trialDivisors layout 66 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_212992 : BitSieve.Slice trialDivisors layout 66 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_229376 : BitSieve.Slice trialDivisors layout 66 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_245760 : BitSieve.Slice trialDivisors layout 66 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_262144 : BitSieve.Slice trialDivisors layout 66 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_278528 : BitSieve.Slice trialDivisors layout 66 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_294912 : BitSieve.Slice trialDivisors layout 66 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_311296 : BitSieve.Slice trialDivisors layout 66 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_327680 : BitSieve.Slice trialDivisors layout 66 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_344064 : BitSieve.Slice trialDivisors layout 66 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_360448 : BitSieve.Slice trialDivisors layout 66 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_376832 : BitSieve.Slice trialDivisors layout 66 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_393216 : BitSieve.Slice trialDivisors layout 66 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_409600 : BitSieve.Slice trialDivisors layout 66 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_425984 : BitSieve.Slice trialDivisors layout 66 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_442368 : BitSieve.Slice trialDivisors layout 66 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_458752 : BitSieve.Slice trialDivisors layout 66 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice66_475136 : BitSieve.Slice trialDivisors layout 66 475136 6780 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask66 : layout.CheckedRange 66 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 481916) (by decide +kernel) ((((slice66_0.append (slice66_16384.append slice66_32768)).append ((slice66_49152.append slice66_65536).append (slice66_81920.append slice66_98304))).append (((slice66_114688.append slice66_131072).append (slice66_147456.append slice66_163840)).append ((slice66_180224.append slice66_196608).append (slice66_212992.append slice66_229376)))).append (((slice66_245760.append (slice66_262144.append slice66_278528)).append ((slice66_294912.append slice66_311296).append (slice66_327680.append slice66_344064))).append (((slice66_360448.append slice66_376832).append (slice66_393216.append slice66_409600)).append ((slice66_425984.append slice66_442368).append (slice66_458752.append slice66_475136)))))

private theorem slice67_0 : BitSieve.Slice trialDivisors layout 67 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_16384 : BitSieve.Slice trialDivisors layout 67 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_32768 : BitSieve.Slice trialDivisors layout 67 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_49152 : BitSieve.Slice trialDivisors layout 67 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_65536 : BitSieve.Slice trialDivisors layout 67 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_81920 : BitSieve.Slice trialDivisors layout 67 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_98304 : BitSieve.Slice trialDivisors layout 67 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_114688 : BitSieve.Slice trialDivisors layout 67 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_131072 : BitSieve.Slice trialDivisors layout 67 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_147456 : BitSieve.Slice trialDivisors layout 67 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_163840 : BitSieve.Slice trialDivisors layout 67 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_180224 : BitSieve.Slice trialDivisors layout 67 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_196608 : BitSieve.Slice trialDivisors layout 67 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_212992 : BitSieve.Slice trialDivisors layout 67 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_229376 : BitSieve.Slice trialDivisors layout 67 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_245760 : BitSieve.Slice trialDivisors layout 67 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_262144 : BitSieve.Slice trialDivisors layout 67 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_278528 : BitSieve.Slice trialDivisors layout 67 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_294912 : BitSieve.Slice trialDivisors layout 67 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_311296 : BitSieve.Slice trialDivisors layout 67 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_327680 : BitSieve.Slice trialDivisors layout 67 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_344064 : BitSieve.Slice trialDivisors layout 67 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_360448 : BitSieve.Slice trialDivisors layout 67 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_376832 : BitSieve.Slice trialDivisors layout 67 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_393216 : BitSieve.Slice trialDivisors layout 67 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_409600 : BitSieve.Slice trialDivisors layout 67 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_425984 : BitSieve.Slice trialDivisors layout 67 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_442368 : BitSieve.Slice trialDivisors layout 67 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_458752 : BitSieve.Slice trialDivisors layout 67 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice67_475136 : BitSieve.Slice trialDivisors layout 67 475136 7263 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask67 : layout.CheckedRange 67 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 482399) (by decide +kernel) ((((slice67_0.append (slice67_16384.append slice67_32768)).append ((slice67_49152.append slice67_65536).append (slice67_81920.append slice67_98304))).append (((slice67_114688.append slice67_131072).append (slice67_147456.append slice67_163840)).append ((slice67_180224.append slice67_196608).append (slice67_212992.append slice67_229376)))).append (((slice67_245760.append (slice67_262144.append slice67_278528)).append ((slice67_294912.append slice67_311296).append (slice67_327680.append slice67_344064))).append (((slice67_360448.append slice67_376832).append (slice67_393216.append slice67_409600)).append ((slice67_425984.append slice67_442368).append (slice67_458752.append slice67_475136)))))

private theorem slice68_0 : BitSieve.Slice trialDivisors layout 68 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_16384 : BitSieve.Slice trialDivisors layout 68 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_32768 : BitSieve.Slice trialDivisors layout 68 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_49152 : BitSieve.Slice trialDivisors layout 68 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_65536 : BitSieve.Slice trialDivisors layout 68 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_81920 : BitSieve.Slice trialDivisors layout 68 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_98304 : BitSieve.Slice trialDivisors layout 68 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_114688 : BitSieve.Slice trialDivisors layout 68 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_131072 : BitSieve.Slice trialDivisors layout 68 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_147456 : BitSieve.Slice trialDivisors layout 68 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_163840 : BitSieve.Slice trialDivisors layout 68 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_180224 : BitSieve.Slice trialDivisors layout 68 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_196608 : BitSieve.Slice trialDivisors layout 68 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_212992 : BitSieve.Slice trialDivisors layout 68 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_229376 : BitSieve.Slice trialDivisors layout 68 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_245760 : BitSieve.Slice trialDivisors layout 68 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_262144 : BitSieve.Slice trialDivisors layout 68 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_278528 : BitSieve.Slice trialDivisors layout 68 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_294912 : BitSieve.Slice trialDivisors layout 68 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_311296 : BitSieve.Slice trialDivisors layout 68 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_327680 : BitSieve.Slice trialDivisors layout 68 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_344064 : BitSieve.Slice trialDivisors layout 68 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_360448 : BitSieve.Slice trialDivisors layout 68 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_376832 : BitSieve.Slice trialDivisors layout 68 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_393216 : BitSieve.Slice trialDivisors layout 68 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_409600 : BitSieve.Slice trialDivisors layout 68 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_425984 : BitSieve.Slice trialDivisors layout 68 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_442368 : BitSieve.Slice trialDivisors layout 68 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_458752 : BitSieve.Slice trialDivisors layout 68 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice68_475136 : BitSieve.Slice trialDivisors layout 68 475136 7745 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask68 : layout.CheckedRange 68 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 482881) (by decide +kernel) ((((slice68_0.append (slice68_16384.append slice68_32768)).append ((slice68_49152.append slice68_65536).append (slice68_81920.append slice68_98304))).append (((slice68_114688.append slice68_131072).append (slice68_147456.append slice68_163840)).append ((slice68_180224.append slice68_196608).append (slice68_212992.append slice68_229376)))).append (((slice68_245760.append (slice68_262144.append slice68_278528)).append ((slice68_294912.append slice68_311296).append (slice68_327680.append slice68_344064))).append (((slice68_360448.append slice68_376832).append (slice68_393216.append slice68_409600)).append ((slice68_425984.append slice68_442368).append (slice68_458752.append slice68_475136)))))

private theorem slice69_0 : BitSieve.Slice trialDivisors layout 69 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_16384 : BitSieve.Slice trialDivisors layout 69 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_32768 : BitSieve.Slice trialDivisors layout 69 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_49152 : BitSieve.Slice trialDivisors layout 69 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_65536 : BitSieve.Slice trialDivisors layout 69 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_81920 : BitSieve.Slice trialDivisors layout 69 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_98304 : BitSieve.Slice trialDivisors layout 69 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_114688 : BitSieve.Slice trialDivisors layout 69 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_131072 : BitSieve.Slice trialDivisors layout 69 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_147456 : BitSieve.Slice trialDivisors layout 69 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_163840 : BitSieve.Slice trialDivisors layout 69 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_180224 : BitSieve.Slice trialDivisors layout 69 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_196608 : BitSieve.Slice trialDivisors layout 69 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_212992 : BitSieve.Slice trialDivisors layout 69 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_229376 : BitSieve.Slice trialDivisors layout 69 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_245760 : BitSieve.Slice trialDivisors layout 69 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_262144 : BitSieve.Slice trialDivisors layout 69 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_278528 : BitSieve.Slice trialDivisors layout 69 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_294912 : BitSieve.Slice trialDivisors layout 69 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_311296 : BitSieve.Slice trialDivisors layout 69 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_327680 : BitSieve.Slice trialDivisors layout 69 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_344064 : BitSieve.Slice trialDivisors layout 69 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_360448 : BitSieve.Slice trialDivisors layout 69 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_376832 : BitSieve.Slice trialDivisors layout 69 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_393216 : BitSieve.Slice trialDivisors layout 69 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_409600 : BitSieve.Slice trialDivisors layout 69 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_425984 : BitSieve.Slice trialDivisors layout 69 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_442368 : BitSieve.Slice trialDivisors layout 69 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_458752 : BitSieve.Slice trialDivisors layout 69 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice69_475136 : BitSieve.Slice trialDivisors layout 69 475136 8228 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask69 : layout.CheckedRange 69 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 483364) (by decide +kernel) ((((slice69_0.append (slice69_16384.append slice69_32768)).append ((slice69_49152.append slice69_65536).append (slice69_81920.append slice69_98304))).append (((slice69_114688.append slice69_131072).append (slice69_147456.append slice69_163840)).append ((slice69_180224.append slice69_196608).append (slice69_212992.append slice69_229376)))).append (((slice69_245760.append (slice69_262144.append slice69_278528)).append ((slice69_294912.append slice69_311296).append (slice69_327680.append slice69_344064))).append (((slice69_360448.append slice69_376832).append (slice69_393216.append slice69_409600)).append ((slice69_425984.append slice69_442368).append (slice69_458752.append slice69_475136)))))

private theorem slice70_0 : BitSieve.Slice trialDivisors layout 70 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_16384 : BitSieve.Slice trialDivisors layout 70 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_32768 : BitSieve.Slice trialDivisors layout 70 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_49152 : BitSieve.Slice trialDivisors layout 70 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_65536 : BitSieve.Slice trialDivisors layout 70 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_81920 : BitSieve.Slice trialDivisors layout 70 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_98304 : BitSieve.Slice trialDivisors layout 70 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_114688 : BitSieve.Slice trialDivisors layout 70 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_131072 : BitSieve.Slice trialDivisors layout 70 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_147456 : BitSieve.Slice trialDivisors layout 70 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_163840 : BitSieve.Slice trialDivisors layout 70 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_180224 : BitSieve.Slice trialDivisors layout 70 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_196608 : BitSieve.Slice trialDivisors layout 70 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_212992 : BitSieve.Slice trialDivisors layout 70 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_229376 : BitSieve.Slice trialDivisors layout 70 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_245760 : BitSieve.Slice trialDivisors layout 70 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_262144 : BitSieve.Slice trialDivisors layout 70 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_278528 : BitSieve.Slice trialDivisors layout 70 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_294912 : BitSieve.Slice trialDivisors layout 70 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_311296 : BitSieve.Slice trialDivisors layout 70 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_327680 : BitSieve.Slice trialDivisors layout 70 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_344064 : BitSieve.Slice trialDivisors layout 70 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_360448 : BitSieve.Slice trialDivisors layout 70 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_376832 : BitSieve.Slice trialDivisors layout 70 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_393216 : BitSieve.Slice trialDivisors layout 70 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_409600 : BitSieve.Slice trialDivisors layout 70 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_425984 : BitSieve.Slice trialDivisors layout 70 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_442368 : BitSieve.Slice trialDivisors layout 70 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_458752 : BitSieve.Slice trialDivisors layout 70 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice70_475136 : BitSieve.Slice trialDivisors layout 70 475136 8711 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask70 : layout.CheckedRange 70 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 483847) (by decide +kernel) ((((slice70_0.append (slice70_16384.append slice70_32768)).append ((slice70_49152.append slice70_65536).append (slice70_81920.append slice70_98304))).append (((slice70_114688.append slice70_131072).append (slice70_147456.append slice70_163840)).append ((slice70_180224.append slice70_196608).append (slice70_212992.append slice70_229376)))).append (((slice70_245760.append (slice70_262144.append slice70_278528)).append ((slice70_294912.append slice70_311296).append (slice70_327680.append slice70_344064))).append (((slice70_360448.append slice70_376832).append (slice70_393216.append slice70_409600)).append ((slice70_425984.append slice70_442368).append (slice70_458752.append slice70_475136)))))

private theorem slice71_0 : BitSieve.Slice trialDivisors layout 71 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_16384 : BitSieve.Slice trialDivisors layout 71 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_32768 : BitSieve.Slice trialDivisors layout 71 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_49152 : BitSieve.Slice trialDivisors layout 71 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_65536 : BitSieve.Slice trialDivisors layout 71 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_81920 : BitSieve.Slice trialDivisors layout 71 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_98304 : BitSieve.Slice trialDivisors layout 71 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_114688 : BitSieve.Slice trialDivisors layout 71 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_131072 : BitSieve.Slice trialDivisors layout 71 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_147456 : BitSieve.Slice trialDivisors layout 71 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_163840 : BitSieve.Slice trialDivisors layout 71 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_180224 : BitSieve.Slice trialDivisors layout 71 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_196608 : BitSieve.Slice trialDivisors layout 71 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_212992 : BitSieve.Slice trialDivisors layout 71 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_229376 : BitSieve.Slice trialDivisors layout 71 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_245760 : BitSieve.Slice trialDivisors layout 71 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_262144 : BitSieve.Slice trialDivisors layout 71 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_278528 : BitSieve.Slice trialDivisors layout 71 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_294912 : BitSieve.Slice trialDivisors layout 71 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_311296 : BitSieve.Slice trialDivisors layout 71 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_327680 : BitSieve.Slice trialDivisors layout 71 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_344064 : BitSieve.Slice trialDivisors layout 71 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_360448 : BitSieve.Slice trialDivisors layout 71 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_376832 : BitSieve.Slice trialDivisors layout 71 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_393216 : BitSieve.Slice trialDivisors layout 71 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_409600 : BitSieve.Slice trialDivisors layout 71 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_425984 : BitSieve.Slice trialDivisors layout 71 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_442368 : BitSieve.Slice trialDivisors layout 71 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_458752 : BitSieve.Slice trialDivisors layout 71 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice71_475136 : BitSieve.Slice trialDivisors layout 71 475136 9195 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask71 : layout.CheckedRange 71 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 484331) (by decide +kernel) ((((slice71_0.append (slice71_16384.append slice71_32768)).append ((slice71_49152.append slice71_65536).append (slice71_81920.append slice71_98304))).append (((slice71_114688.append slice71_131072).append (slice71_147456.append slice71_163840)).append ((slice71_180224.append slice71_196608).append (slice71_212992.append slice71_229376)))).append (((slice71_245760.append (slice71_262144.append slice71_278528)).append ((slice71_294912.append slice71_311296).append (slice71_327680.append slice71_344064))).append (((slice71_360448.append slice71_376832).append (slice71_393216.append slice71_409600)).append ((slice71_425984.append slice71_442368).append (slice71_458752.append slice71_475136)))))

theorem windowRange64 : layout.CheckedRange 64 8 :=
  (((mask64.append mask65).append (mask66.append mask67)).append ((mask68.append mask69).append (mask70.append mask71)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart29
