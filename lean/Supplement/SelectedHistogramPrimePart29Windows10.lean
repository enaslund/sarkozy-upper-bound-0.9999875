module

public import Supplement.SelectedHistogramPrimePart29Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart29

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice80_0 : BitSieve.Slice trialDivisors layout 80 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_16384 : BitSieve.Slice trialDivisors layout 80 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_32768 : BitSieve.Slice trialDivisors layout 80 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_49152 : BitSieve.Slice trialDivisors layout 80 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_65536 : BitSieve.Slice trialDivisors layout 80 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_81920 : BitSieve.Slice trialDivisors layout 80 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_98304 : BitSieve.Slice trialDivisors layout 80 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_114688 : BitSieve.Slice trialDivisors layout 80 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_131072 : BitSieve.Slice trialDivisors layout 80 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_147456 : BitSieve.Slice trialDivisors layout 80 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_163840 : BitSieve.Slice trialDivisors layout 80 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_180224 : BitSieve.Slice trialDivisors layout 80 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_196608 : BitSieve.Slice trialDivisors layout 80 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_212992 : BitSieve.Slice trialDivisors layout 80 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_229376 : BitSieve.Slice trialDivisors layout 80 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_245760 : BitSieve.Slice trialDivisors layout 80 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_262144 : BitSieve.Slice trialDivisors layout 80 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_278528 : BitSieve.Slice trialDivisors layout 80 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_294912 : BitSieve.Slice trialDivisors layout 80 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_311296 : BitSieve.Slice trialDivisors layout 80 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_327680 : BitSieve.Slice trialDivisors layout 80 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_344064 : BitSieve.Slice trialDivisors layout 80 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_360448 : BitSieve.Slice trialDivisors layout 80 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_376832 : BitSieve.Slice trialDivisors layout 80 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_393216 : BitSieve.Slice trialDivisors layout 80 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_409600 : BitSieve.Slice trialDivisors layout 80 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_425984 : BitSieve.Slice trialDivisors layout 80 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_442368 : BitSieve.Slice trialDivisors layout 80 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_458752 : BitSieve.Slice trialDivisors layout 80 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice80_475136 : BitSieve.Slice trialDivisors layout 80 475136 13571 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask80 : layout.CheckedRange 80 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 488707) (by decide +kernel) ((((slice80_0.append (slice80_16384.append slice80_32768)).append ((slice80_49152.append slice80_65536).append (slice80_81920.append slice80_98304))).append (((slice80_114688.append slice80_131072).append (slice80_147456.append slice80_163840)).append ((slice80_180224.append slice80_196608).append (slice80_212992.append slice80_229376)))).append (((slice80_245760.append (slice80_262144.append slice80_278528)).append ((slice80_294912.append slice80_311296).append (slice80_327680.append slice80_344064))).append (((slice80_360448.append slice80_376832).append (slice80_393216.append slice80_409600)).append ((slice80_425984.append slice80_442368).append (slice80_458752.append slice80_475136)))))

private theorem slice81_0 : BitSieve.Slice trialDivisors layout 81 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_16384 : BitSieve.Slice trialDivisors layout 81 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_32768 : BitSieve.Slice trialDivisors layout 81 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_49152 : BitSieve.Slice trialDivisors layout 81 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_65536 : BitSieve.Slice trialDivisors layout 81 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_81920 : BitSieve.Slice trialDivisors layout 81 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_98304 : BitSieve.Slice trialDivisors layout 81 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_114688 : BitSieve.Slice trialDivisors layout 81 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_131072 : BitSieve.Slice trialDivisors layout 81 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_147456 : BitSieve.Slice trialDivisors layout 81 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_163840 : BitSieve.Slice trialDivisors layout 81 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_180224 : BitSieve.Slice trialDivisors layout 81 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_196608 : BitSieve.Slice trialDivisors layout 81 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_212992 : BitSieve.Slice trialDivisors layout 81 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_229376 : BitSieve.Slice trialDivisors layout 81 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_245760 : BitSieve.Slice trialDivisors layout 81 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_262144 : BitSieve.Slice trialDivisors layout 81 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_278528 : BitSieve.Slice trialDivisors layout 81 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_294912 : BitSieve.Slice trialDivisors layout 81 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_311296 : BitSieve.Slice trialDivisors layout 81 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_327680 : BitSieve.Slice trialDivisors layout 81 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_344064 : BitSieve.Slice trialDivisors layout 81 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_360448 : BitSieve.Slice trialDivisors layout 81 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_376832 : BitSieve.Slice trialDivisors layout 81 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_393216 : BitSieve.Slice trialDivisors layout 81 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_409600 : BitSieve.Slice trialDivisors layout 81 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_425984 : BitSieve.Slice trialDivisors layout 81 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_442368 : BitSieve.Slice trialDivisors layout 81 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_458752 : BitSieve.Slice trialDivisors layout 81 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice81_475136 : BitSieve.Slice trialDivisors layout 81 475136 14060 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask81 : layout.CheckedRange 81 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 489196) (by decide +kernel) ((((slice81_0.append (slice81_16384.append slice81_32768)).append ((slice81_49152.append slice81_65536).append (slice81_81920.append slice81_98304))).append (((slice81_114688.append slice81_131072).append (slice81_147456.append slice81_163840)).append ((slice81_180224.append slice81_196608).append (slice81_212992.append slice81_229376)))).append (((slice81_245760.append (slice81_262144.append slice81_278528)).append ((slice81_294912.append slice81_311296).append (slice81_327680.append slice81_344064))).append (((slice81_360448.append slice81_376832).append (slice81_393216.append slice81_409600)).append ((slice81_425984.append slice81_442368).append (slice81_458752.append slice81_475136)))))

private theorem slice82_0 : BitSieve.Slice trialDivisors layout 82 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_16384 : BitSieve.Slice trialDivisors layout 82 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_32768 : BitSieve.Slice trialDivisors layout 82 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_49152 : BitSieve.Slice trialDivisors layout 82 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_65536 : BitSieve.Slice trialDivisors layout 82 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_81920 : BitSieve.Slice trialDivisors layout 82 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_98304 : BitSieve.Slice trialDivisors layout 82 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_114688 : BitSieve.Slice trialDivisors layout 82 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_131072 : BitSieve.Slice trialDivisors layout 82 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_147456 : BitSieve.Slice trialDivisors layout 82 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_163840 : BitSieve.Slice trialDivisors layout 82 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_180224 : BitSieve.Slice trialDivisors layout 82 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_196608 : BitSieve.Slice trialDivisors layout 82 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_212992 : BitSieve.Slice trialDivisors layout 82 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_229376 : BitSieve.Slice trialDivisors layout 82 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_245760 : BitSieve.Slice trialDivisors layout 82 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_262144 : BitSieve.Slice trialDivisors layout 82 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_278528 : BitSieve.Slice trialDivisors layout 82 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_294912 : BitSieve.Slice trialDivisors layout 82 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_311296 : BitSieve.Slice trialDivisors layout 82 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_327680 : BitSieve.Slice trialDivisors layout 82 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_344064 : BitSieve.Slice trialDivisors layout 82 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_360448 : BitSieve.Slice trialDivisors layout 82 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_376832 : BitSieve.Slice trialDivisors layout 82 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_393216 : BitSieve.Slice trialDivisors layout 82 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_409600 : BitSieve.Slice trialDivisors layout 82 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_425984 : BitSieve.Slice trialDivisors layout 82 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_442368 : BitSieve.Slice trialDivisors layout 82 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_458752 : BitSieve.Slice trialDivisors layout 82 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice82_475136 : BitSieve.Slice trialDivisors layout 82 475136 14550 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask82 : layout.CheckedRange 82 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 489686) (by decide +kernel) ((((slice82_0.append (slice82_16384.append slice82_32768)).append ((slice82_49152.append slice82_65536).append (slice82_81920.append slice82_98304))).append (((slice82_114688.append slice82_131072).append (slice82_147456.append slice82_163840)).append ((slice82_180224.append slice82_196608).append (slice82_212992.append slice82_229376)))).append (((slice82_245760.append (slice82_262144.append slice82_278528)).append ((slice82_294912.append slice82_311296).append (slice82_327680.append slice82_344064))).append (((slice82_360448.append slice82_376832).append (slice82_393216.append slice82_409600)).append ((slice82_425984.append slice82_442368).append (slice82_458752.append slice82_475136)))))

private theorem slice83_0 : BitSieve.Slice trialDivisors layout 83 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_16384 : BitSieve.Slice trialDivisors layout 83 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_32768 : BitSieve.Slice trialDivisors layout 83 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_49152 : BitSieve.Slice trialDivisors layout 83 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_65536 : BitSieve.Slice trialDivisors layout 83 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_81920 : BitSieve.Slice trialDivisors layout 83 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_98304 : BitSieve.Slice trialDivisors layout 83 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_114688 : BitSieve.Slice trialDivisors layout 83 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_131072 : BitSieve.Slice trialDivisors layout 83 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_147456 : BitSieve.Slice trialDivisors layout 83 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_163840 : BitSieve.Slice trialDivisors layout 83 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_180224 : BitSieve.Slice trialDivisors layout 83 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_196608 : BitSieve.Slice trialDivisors layout 83 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_212992 : BitSieve.Slice trialDivisors layout 83 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_229376 : BitSieve.Slice trialDivisors layout 83 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_245760 : BitSieve.Slice trialDivisors layout 83 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_262144 : BitSieve.Slice trialDivisors layout 83 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_278528 : BitSieve.Slice trialDivisors layout 83 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_294912 : BitSieve.Slice trialDivisors layout 83 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_311296 : BitSieve.Slice trialDivisors layout 83 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_327680 : BitSieve.Slice trialDivisors layout 83 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_344064 : BitSieve.Slice trialDivisors layout 83 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_360448 : BitSieve.Slice trialDivisors layout 83 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_376832 : BitSieve.Slice trialDivisors layout 83 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_393216 : BitSieve.Slice trialDivisors layout 83 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_409600 : BitSieve.Slice trialDivisors layout 83 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_425984 : BitSieve.Slice trialDivisors layout 83 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_442368 : BitSieve.Slice trialDivisors layout 83 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_458752 : BitSieve.Slice trialDivisors layout 83 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice83_475136 : BitSieve.Slice trialDivisors layout 83 475136 15039 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask83 : layout.CheckedRange 83 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 490175) (by decide +kernel) ((((slice83_0.append (slice83_16384.append slice83_32768)).append ((slice83_49152.append slice83_65536).append (slice83_81920.append slice83_98304))).append (((slice83_114688.append slice83_131072).append (slice83_147456.append slice83_163840)).append ((slice83_180224.append slice83_196608).append (slice83_212992.append slice83_229376)))).append (((slice83_245760.append (slice83_262144.append slice83_278528)).append ((slice83_294912.append slice83_311296).append (slice83_327680.append slice83_344064))).append (((slice83_360448.append slice83_376832).append (slice83_393216.append slice83_409600)).append ((slice83_425984.append slice83_442368).append (slice83_458752.append slice83_475136)))))

private theorem slice84_0 : BitSieve.Slice trialDivisors layout 84 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_16384 : BitSieve.Slice trialDivisors layout 84 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_32768 : BitSieve.Slice trialDivisors layout 84 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_49152 : BitSieve.Slice trialDivisors layout 84 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_65536 : BitSieve.Slice trialDivisors layout 84 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_81920 : BitSieve.Slice trialDivisors layout 84 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_98304 : BitSieve.Slice trialDivisors layout 84 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_114688 : BitSieve.Slice trialDivisors layout 84 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_131072 : BitSieve.Slice trialDivisors layout 84 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_147456 : BitSieve.Slice trialDivisors layout 84 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_163840 : BitSieve.Slice trialDivisors layout 84 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_180224 : BitSieve.Slice trialDivisors layout 84 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_196608 : BitSieve.Slice trialDivisors layout 84 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_212992 : BitSieve.Slice trialDivisors layout 84 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_229376 : BitSieve.Slice trialDivisors layout 84 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_245760 : BitSieve.Slice trialDivisors layout 84 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_262144 : BitSieve.Slice trialDivisors layout 84 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_278528 : BitSieve.Slice trialDivisors layout 84 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_294912 : BitSieve.Slice trialDivisors layout 84 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_311296 : BitSieve.Slice trialDivisors layout 84 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_327680 : BitSieve.Slice trialDivisors layout 84 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_344064 : BitSieve.Slice trialDivisors layout 84 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_360448 : BitSieve.Slice trialDivisors layout 84 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_376832 : BitSieve.Slice trialDivisors layout 84 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_393216 : BitSieve.Slice trialDivisors layout 84 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_409600 : BitSieve.Slice trialDivisors layout 84 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_425984 : BitSieve.Slice trialDivisors layout 84 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_442368 : BitSieve.Slice trialDivisors layout 84 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_458752 : BitSieve.Slice trialDivisors layout 84 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice84_475136 : BitSieve.Slice trialDivisors layout 84 475136 15529 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask84 : layout.CheckedRange 84 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 490665) (by decide +kernel) ((((slice84_0.append (slice84_16384.append slice84_32768)).append ((slice84_49152.append slice84_65536).append (slice84_81920.append slice84_98304))).append (((slice84_114688.append slice84_131072).append (slice84_147456.append slice84_163840)).append ((slice84_180224.append slice84_196608).append (slice84_212992.append slice84_229376)))).append (((slice84_245760.append (slice84_262144.append slice84_278528)).append ((slice84_294912.append slice84_311296).append (slice84_327680.append slice84_344064))).append (((slice84_360448.append slice84_376832).append (slice84_393216.append slice84_409600)).append ((slice84_425984.append slice84_442368).append (slice84_458752.append slice84_475136)))))

private theorem slice85_0 : BitSieve.Slice trialDivisors layout 85 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_16384 : BitSieve.Slice trialDivisors layout 85 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_32768 : BitSieve.Slice trialDivisors layout 85 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_49152 : BitSieve.Slice trialDivisors layout 85 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_65536 : BitSieve.Slice trialDivisors layout 85 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_81920 : BitSieve.Slice trialDivisors layout 85 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_98304 : BitSieve.Slice trialDivisors layout 85 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_114688 : BitSieve.Slice trialDivisors layout 85 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_131072 : BitSieve.Slice trialDivisors layout 85 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_147456 : BitSieve.Slice trialDivisors layout 85 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_163840 : BitSieve.Slice trialDivisors layout 85 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_180224 : BitSieve.Slice trialDivisors layout 85 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_196608 : BitSieve.Slice trialDivisors layout 85 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_212992 : BitSieve.Slice trialDivisors layout 85 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_229376 : BitSieve.Slice trialDivisors layout 85 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_245760 : BitSieve.Slice trialDivisors layout 85 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_262144 : BitSieve.Slice trialDivisors layout 85 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_278528 : BitSieve.Slice trialDivisors layout 85 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_294912 : BitSieve.Slice trialDivisors layout 85 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_311296 : BitSieve.Slice trialDivisors layout 85 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_327680 : BitSieve.Slice trialDivisors layout 85 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_344064 : BitSieve.Slice trialDivisors layout 85 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_360448 : BitSieve.Slice trialDivisors layout 85 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_376832 : BitSieve.Slice trialDivisors layout 85 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_393216 : BitSieve.Slice trialDivisors layout 85 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_409600 : BitSieve.Slice trialDivisors layout 85 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_425984 : BitSieve.Slice trialDivisors layout 85 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_442368 : BitSieve.Slice trialDivisors layout 85 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_458752 : BitSieve.Slice trialDivisors layout 85 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice85_475136 : BitSieve.Slice trialDivisors layout 85 475136 16020 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask85 : layout.CheckedRange 85 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 491156) (by decide +kernel) ((((slice85_0.append (slice85_16384.append slice85_32768)).append ((slice85_49152.append slice85_65536).append (slice85_81920.append slice85_98304))).append (((slice85_114688.append slice85_131072).append (slice85_147456.append slice85_163840)).append ((slice85_180224.append slice85_196608).append (slice85_212992.append slice85_229376)))).append (((slice85_245760.append (slice85_262144.append slice85_278528)).append ((slice85_294912.append slice85_311296).append (slice85_327680.append slice85_344064))).append (((slice85_360448.append slice85_376832).append (slice85_393216.append slice85_409600)).append ((slice85_425984.append slice85_442368).append (slice85_458752.append slice85_475136)))))

private theorem slice86_0 : BitSieve.Slice trialDivisors layout 86 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_16384 : BitSieve.Slice trialDivisors layout 86 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_32768 : BitSieve.Slice trialDivisors layout 86 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_49152 : BitSieve.Slice trialDivisors layout 86 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_65536 : BitSieve.Slice trialDivisors layout 86 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_81920 : BitSieve.Slice trialDivisors layout 86 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_98304 : BitSieve.Slice trialDivisors layout 86 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_114688 : BitSieve.Slice trialDivisors layout 86 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_131072 : BitSieve.Slice trialDivisors layout 86 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_147456 : BitSieve.Slice trialDivisors layout 86 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_163840 : BitSieve.Slice trialDivisors layout 86 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_180224 : BitSieve.Slice trialDivisors layout 86 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_196608 : BitSieve.Slice trialDivisors layout 86 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_212992 : BitSieve.Slice trialDivisors layout 86 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_229376 : BitSieve.Slice trialDivisors layout 86 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_245760 : BitSieve.Slice trialDivisors layout 86 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_262144 : BitSieve.Slice trialDivisors layout 86 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_278528 : BitSieve.Slice trialDivisors layout 86 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_294912 : BitSieve.Slice trialDivisors layout 86 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_311296 : BitSieve.Slice trialDivisors layout 86 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_327680 : BitSieve.Slice trialDivisors layout 86 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_344064 : BitSieve.Slice trialDivisors layout 86 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_360448 : BitSieve.Slice trialDivisors layout 86 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_376832 : BitSieve.Slice trialDivisors layout 86 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_393216 : BitSieve.Slice trialDivisors layout 86 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_409600 : BitSieve.Slice trialDivisors layout 86 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_425984 : BitSieve.Slice trialDivisors layout 86 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_442368 : BitSieve.Slice trialDivisors layout 86 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_458752 : BitSieve.Slice trialDivisors layout 86 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_475136 : BitSieve.Slice trialDivisors layout 86 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice86_491520 : BitSieve.Slice trialDivisors layout 86 491520 127 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask86 : layout.CheckedRange 86 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 491647) (by decide +kernel) ((((slice86_0.append (slice86_16384.append slice86_32768)).append ((slice86_49152.append slice86_65536).append (slice86_81920.append slice86_98304))).append (((slice86_114688.append slice86_131072).append (slice86_147456.append slice86_163840)).append ((slice86_180224.append slice86_196608).append (slice86_212992.append slice86_229376)))).append ((((slice86_245760.append slice86_262144).append (slice86_278528.append slice86_294912)).append ((slice86_311296.append slice86_327680).append (slice86_344064.append slice86_360448))).append (((slice86_376832.append slice86_393216).append (slice86_409600.append slice86_425984)).append ((slice86_442368.append slice86_458752).append (slice86_475136.append slice86_491520)))))

private theorem slice87_0 : BitSieve.Slice trialDivisors layout 87 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_16384 : BitSieve.Slice trialDivisors layout 87 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_32768 : BitSieve.Slice trialDivisors layout 87 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_49152 : BitSieve.Slice trialDivisors layout 87 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_65536 : BitSieve.Slice trialDivisors layout 87 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_81920 : BitSieve.Slice trialDivisors layout 87 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_98304 : BitSieve.Slice trialDivisors layout 87 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_114688 : BitSieve.Slice trialDivisors layout 87 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_131072 : BitSieve.Slice trialDivisors layout 87 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_147456 : BitSieve.Slice trialDivisors layout 87 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_163840 : BitSieve.Slice trialDivisors layout 87 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_180224 : BitSieve.Slice trialDivisors layout 87 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_196608 : BitSieve.Slice trialDivisors layout 87 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_212992 : BitSieve.Slice trialDivisors layout 87 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_229376 : BitSieve.Slice trialDivisors layout 87 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_245760 : BitSieve.Slice trialDivisors layout 87 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_262144 : BitSieve.Slice trialDivisors layout 87 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_278528 : BitSieve.Slice trialDivisors layout 87 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_294912 : BitSieve.Slice trialDivisors layout 87 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_311296 : BitSieve.Slice trialDivisors layout 87 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_327680 : BitSieve.Slice trialDivisors layout 87 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_344064 : BitSieve.Slice trialDivisors layout 87 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_360448 : BitSieve.Slice trialDivisors layout 87 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_376832 : BitSieve.Slice trialDivisors layout 87 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_393216 : BitSieve.Slice trialDivisors layout 87 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_409600 : BitSieve.Slice trialDivisors layout 87 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_425984 : BitSieve.Slice trialDivisors layout 87 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_442368 : BitSieve.Slice trialDivisors layout 87 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_458752 : BitSieve.Slice trialDivisors layout 87 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_475136 : BitSieve.Slice trialDivisors layout 87 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice87_491520 : BitSieve.Slice trialDivisors layout 87 491520 618 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask87 : layout.CheckedRange 87 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 492138) (by decide +kernel) ((((slice87_0.append (slice87_16384.append slice87_32768)).append ((slice87_49152.append slice87_65536).append (slice87_81920.append slice87_98304))).append (((slice87_114688.append slice87_131072).append (slice87_147456.append slice87_163840)).append ((slice87_180224.append slice87_196608).append (slice87_212992.append slice87_229376)))).append ((((slice87_245760.append slice87_262144).append (slice87_278528.append slice87_294912)).append ((slice87_311296.append slice87_327680).append (slice87_344064.append slice87_360448))).append (((slice87_376832.append slice87_393216).append (slice87_409600.append slice87_425984)).append ((slice87_442368.append slice87_458752).append (slice87_475136.append slice87_491520)))))

theorem windowRange80 : layout.CheckedRange 80 8 :=
  (((mask80.append mask81).append (mask82.append mask83)).append ((mask84.append mask85).append (mask86.append mask87)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart29
