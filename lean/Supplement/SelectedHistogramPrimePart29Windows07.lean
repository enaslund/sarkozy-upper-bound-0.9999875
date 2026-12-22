module

public import Supplement.SelectedHistogramPrimePart29Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart29

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice56_0 : BitSieve.Slice trialDivisors layout 56 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_16384 : BitSieve.Slice trialDivisors layout 56 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_32768 : BitSieve.Slice trialDivisors layout 56 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_49152 : BitSieve.Slice trialDivisors layout 56 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_65536 : BitSieve.Slice trialDivisors layout 56 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_81920 : BitSieve.Slice trialDivisors layout 56 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_98304 : BitSieve.Slice trialDivisors layout 56 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_114688 : BitSieve.Slice trialDivisors layout 56 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_131072 : BitSieve.Slice trialDivisors layout 56 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_147456 : BitSieve.Slice trialDivisors layout 56 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_163840 : BitSieve.Slice trialDivisors layout 56 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_180224 : BitSieve.Slice trialDivisors layout 56 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_196608 : BitSieve.Slice trialDivisors layout 56 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_212992 : BitSieve.Slice trialDivisors layout 56 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_229376 : BitSieve.Slice trialDivisors layout 56 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_245760 : BitSieve.Slice trialDivisors layout 56 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_262144 : BitSieve.Slice trialDivisors layout 56 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_278528 : BitSieve.Slice trialDivisors layout 56 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_294912 : BitSieve.Slice trialDivisors layout 56 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_311296 : BitSieve.Slice trialDivisors layout 56 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_327680 : BitSieve.Slice trialDivisors layout 56 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_344064 : BitSieve.Slice trialDivisors layout 56 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_360448 : BitSieve.Slice trialDivisors layout 56 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_376832 : BitSieve.Slice trialDivisors layout 56 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_393216 : BitSieve.Slice trialDivisors layout 56 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_409600 : BitSieve.Slice trialDivisors layout 56 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_425984 : BitSieve.Slice trialDivisors layout 56 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_442368 : BitSieve.Slice trialDivisors layout 56 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_458752 : BitSieve.Slice trialDivisors layout 56 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice56_475136 : BitSieve.Slice trialDivisors layout 56 475136 1988 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask56 : layout.CheckedRange 56 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 477124) (by decide +kernel) ((((slice56_0.append (slice56_16384.append slice56_32768)).append ((slice56_49152.append slice56_65536).append (slice56_81920.append slice56_98304))).append (((slice56_114688.append slice56_131072).append (slice56_147456.append slice56_163840)).append ((slice56_180224.append slice56_196608).append (slice56_212992.append slice56_229376)))).append (((slice56_245760.append (slice56_262144.append slice56_278528)).append ((slice56_294912.append slice56_311296).append (slice56_327680.append slice56_344064))).append (((slice56_360448.append slice56_376832).append (slice56_393216.append slice56_409600)).append ((slice56_425984.append slice56_442368).append (slice56_458752.append slice56_475136)))))

private theorem slice57_0 : BitSieve.Slice trialDivisors layout 57 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_16384 : BitSieve.Slice trialDivisors layout 57 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_32768 : BitSieve.Slice trialDivisors layout 57 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_49152 : BitSieve.Slice trialDivisors layout 57 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_65536 : BitSieve.Slice trialDivisors layout 57 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_81920 : BitSieve.Slice trialDivisors layout 57 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_98304 : BitSieve.Slice trialDivisors layout 57 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_114688 : BitSieve.Slice trialDivisors layout 57 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_131072 : BitSieve.Slice trialDivisors layout 57 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_147456 : BitSieve.Slice trialDivisors layout 57 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_163840 : BitSieve.Slice trialDivisors layout 57 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_180224 : BitSieve.Slice trialDivisors layout 57 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_196608 : BitSieve.Slice trialDivisors layout 57 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_212992 : BitSieve.Slice trialDivisors layout 57 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_229376 : BitSieve.Slice trialDivisors layout 57 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_245760 : BitSieve.Slice trialDivisors layout 57 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_262144 : BitSieve.Slice trialDivisors layout 57 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_278528 : BitSieve.Slice trialDivisors layout 57 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_294912 : BitSieve.Slice trialDivisors layout 57 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_311296 : BitSieve.Slice trialDivisors layout 57 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_327680 : BitSieve.Slice trialDivisors layout 57 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_344064 : BitSieve.Slice trialDivisors layout 57 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_360448 : BitSieve.Slice trialDivisors layout 57 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_376832 : BitSieve.Slice trialDivisors layout 57 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_393216 : BitSieve.Slice trialDivisors layout 57 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_409600 : BitSieve.Slice trialDivisors layout 57 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_425984 : BitSieve.Slice trialDivisors layout 57 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_442368 : BitSieve.Slice trialDivisors layout 57 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_458752 : BitSieve.Slice trialDivisors layout 57 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice57_475136 : BitSieve.Slice trialDivisors layout 57 475136 2465 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask57 : layout.CheckedRange 57 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 477601) (by decide +kernel) ((((slice57_0.append (slice57_16384.append slice57_32768)).append ((slice57_49152.append slice57_65536).append (slice57_81920.append slice57_98304))).append (((slice57_114688.append slice57_131072).append (slice57_147456.append slice57_163840)).append ((slice57_180224.append slice57_196608).append (slice57_212992.append slice57_229376)))).append (((slice57_245760.append (slice57_262144.append slice57_278528)).append ((slice57_294912.append slice57_311296).append (slice57_327680.append slice57_344064))).append (((slice57_360448.append slice57_376832).append (slice57_393216.append slice57_409600)).append ((slice57_425984.append slice57_442368).append (slice57_458752.append slice57_475136)))))

private theorem slice58_0 : BitSieve.Slice trialDivisors layout 58 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_16384 : BitSieve.Slice trialDivisors layout 58 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_32768 : BitSieve.Slice trialDivisors layout 58 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_49152 : BitSieve.Slice trialDivisors layout 58 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_65536 : BitSieve.Slice trialDivisors layout 58 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_81920 : BitSieve.Slice trialDivisors layout 58 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_98304 : BitSieve.Slice trialDivisors layout 58 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_114688 : BitSieve.Slice trialDivisors layout 58 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_131072 : BitSieve.Slice trialDivisors layout 58 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_147456 : BitSieve.Slice trialDivisors layout 58 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_163840 : BitSieve.Slice trialDivisors layout 58 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_180224 : BitSieve.Slice trialDivisors layout 58 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_196608 : BitSieve.Slice trialDivisors layout 58 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_212992 : BitSieve.Slice trialDivisors layout 58 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_229376 : BitSieve.Slice trialDivisors layout 58 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_245760 : BitSieve.Slice trialDivisors layout 58 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_262144 : BitSieve.Slice trialDivisors layout 58 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_278528 : BitSieve.Slice trialDivisors layout 58 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_294912 : BitSieve.Slice trialDivisors layout 58 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_311296 : BitSieve.Slice trialDivisors layout 58 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_327680 : BitSieve.Slice trialDivisors layout 58 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_344064 : BitSieve.Slice trialDivisors layout 58 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_360448 : BitSieve.Slice trialDivisors layout 58 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_376832 : BitSieve.Slice trialDivisors layout 58 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_393216 : BitSieve.Slice trialDivisors layout 58 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_409600 : BitSieve.Slice trialDivisors layout 58 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_425984 : BitSieve.Slice trialDivisors layout 58 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_442368 : BitSieve.Slice trialDivisors layout 58 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_458752 : BitSieve.Slice trialDivisors layout 58 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice58_475136 : BitSieve.Slice trialDivisors layout 58 475136 2942 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask58 : layout.CheckedRange 58 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 478078) (by decide +kernel) ((((slice58_0.append (slice58_16384.append slice58_32768)).append ((slice58_49152.append slice58_65536).append (slice58_81920.append slice58_98304))).append (((slice58_114688.append slice58_131072).append (slice58_147456.append slice58_163840)).append ((slice58_180224.append slice58_196608).append (slice58_212992.append slice58_229376)))).append (((slice58_245760.append (slice58_262144.append slice58_278528)).append ((slice58_294912.append slice58_311296).append (slice58_327680.append slice58_344064))).append (((slice58_360448.append slice58_376832).append (slice58_393216.append slice58_409600)).append ((slice58_425984.append slice58_442368).append (slice58_458752.append slice58_475136)))))

private theorem slice59_0 : BitSieve.Slice trialDivisors layout 59 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_16384 : BitSieve.Slice trialDivisors layout 59 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_32768 : BitSieve.Slice trialDivisors layout 59 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_49152 : BitSieve.Slice trialDivisors layout 59 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_65536 : BitSieve.Slice trialDivisors layout 59 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_81920 : BitSieve.Slice trialDivisors layout 59 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_98304 : BitSieve.Slice trialDivisors layout 59 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_114688 : BitSieve.Slice trialDivisors layout 59 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_131072 : BitSieve.Slice trialDivisors layout 59 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_147456 : BitSieve.Slice trialDivisors layout 59 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_163840 : BitSieve.Slice trialDivisors layout 59 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_180224 : BitSieve.Slice trialDivisors layout 59 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_196608 : BitSieve.Slice trialDivisors layout 59 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_212992 : BitSieve.Slice trialDivisors layout 59 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_229376 : BitSieve.Slice trialDivisors layout 59 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_245760 : BitSieve.Slice trialDivisors layout 59 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_262144 : BitSieve.Slice trialDivisors layout 59 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_278528 : BitSieve.Slice trialDivisors layout 59 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_294912 : BitSieve.Slice trialDivisors layout 59 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_311296 : BitSieve.Slice trialDivisors layout 59 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_327680 : BitSieve.Slice trialDivisors layout 59 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_344064 : BitSieve.Slice trialDivisors layout 59 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_360448 : BitSieve.Slice trialDivisors layout 59 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_376832 : BitSieve.Slice trialDivisors layout 59 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_393216 : BitSieve.Slice trialDivisors layout 59 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_409600 : BitSieve.Slice trialDivisors layout 59 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_425984 : BitSieve.Slice trialDivisors layout 59 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_442368 : BitSieve.Slice trialDivisors layout 59 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_458752 : BitSieve.Slice trialDivisors layout 59 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice59_475136 : BitSieve.Slice trialDivisors layout 59 475136 3421 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask59 : layout.CheckedRange 59 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 478557) (by decide +kernel) ((((slice59_0.append (slice59_16384.append slice59_32768)).append ((slice59_49152.append slice59_65536).append (slice59_81920.append slice59_98304))).append (((slice59_114688.append slice59_131072).append (slice59_147456.append slice59_163840)).append ((slice59_180224.append slice59_196608).append (slice59_212992.append slice59_229376)))).append (((slice59_245760.append (slice59_262144.append slice59_278528)).append ((slice59_294912.append slice59_311296).append (slice59_327680.append slice59_344064))).append (((slice59_360448.append slice59_376832).append (slice59_393216.append slice59_409600)).append ((slice59_425984.append slice59_442368).append (slice59_458752.append slice59_475136)))))

private theorem slice60_0 : BitSieve.Slice trialDivisors layout 60 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_16384 : BitSieve.Slice trialDivisors layout 60 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_32768 : BitSieve.Slice trialDivisors layout 60 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_49152 : BitSieve.Slice trialDivisors layout 60 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_65536 : BitSieve.Slice trialDivisors layout 60 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_81920 : BitSieve.Slice trialDivisors layout 60 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_98304 : BitSieve.Slice trialDivisors layout 60 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_114688 : BitSieve.Slice trialDivisors layout 60 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_131072 : BitSieve.Slice trialDivisors layout 60 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_147456 : BitSieve.Slice trialDivisors layout 60 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_163840 : BitSieve.Slice trialDivisors layout 60 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_180224 : BitSieve.Slice trialDivisors layout 60 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_196608 : BitSieve.Slice trialDivisors layout 60 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_212992 : BitSieve.Slice trialDivisors layout 60 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_229376 : BitSieve.Slice trialDivisors layout 60 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_245760 : BitSieve.Slice trialDivisors layout 60 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_262144 : BitSieve.Slice trialDivisors layout 60 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_278528 : BitSieve.Slice trialDivisors layout 60 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_294912 : BitSieve.Slice trialDivisors layout 60 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_311296 : BitSieve.Slice trialDivisors layout 60 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_327680 : BitSieve.Slice trialDivisors layout 60 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_344064 : BitSieve.Slice trialDivisors layout 60 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_360448 : BitSieve.Slice trialDivisors layout 60 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_376832 : BitSieve.Slice trialDivisors layout 60 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_393216 : BitSieve.Slice trialDivisors layout 60 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_409600 : BitSieve.Slice trialDivisors layout 60 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_425984 : BitSieve.Slice trialDivisors layout 60 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_442368 : BitSieve.Slice trialDivisors layout 60 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_458752 : BitSieve.Slice trialDivisors layout 60 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice60_475136 : BitSieve.Slice trialDivisors layout 60 475136 3899 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask60 : layout.CheckedRange 60 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 479035) (by decide +kernel) ((((slice60_0.append (slice60_16384.append slice60_32768)).append ((slice60_49152.append slice60_65536).append (slice60_81920.append slice60_98304))).append (((slice60_114688.append slice60_131072).append (slice60_147456.append slice60_163840)).append ((slice60_180224.append slice60_196608).append (slice60_212992.append slice60_229376)))).append (((slice60_245760.append (slice60_262144.append slice60_278528)).append ((slice60_294912.append slice60_311296).append (slice60_327680.append slice60_344064))).append (((slice60_360448.append slice60_376832).append (slice60_393216.append slice60_409600)).append ((slice60_425984.append slice60_442368).append (slice60_458752.append slice60_475136)))))

private theorem slice61_0 : BitSieve.Slice trialDivisors layout 61 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_16384 : BitSieve.Slice trialDivisors layout 61 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_32768 : BitSieve.Slice trialDivisors layout 61 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_49152 : BitSieve.Slice trialDivisors layout 61 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_65536 : BitSieve.Slice trialDivisors layout 61 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_81920 : BitSieve.Slice trialDivisors layout 61 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_98304 : BitSieve.Slice trialDivisors layout 61 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_114688 : BitSieve.Slice trialDivisors layout 61 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_131072 : BitSieve.Slice trialDivisors layout 61 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_147456 : BitSieve.Slice trialDivisors layout 61 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_163840 : BitSieve.Slice trialDivisors layout 61 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_180224 : BitSieve.Slice trialDivisors layout 61 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_196608 : BitSieve.Slice trialDivisors layout 61 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_212992 : BitSieve.Slice trialDivisors layout 61 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_229376 : BitSieve.Slice trialDivisors layout 61 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_245760 : BitSieve.Slice trialDivisors layout 61 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_262144 : BitSieve.Slice trialDivisors layout 61 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_278528 : BitSieve.Slice trialDivisors layout 61 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_294912 : BitSieve.Slice trialDivisors layout 61 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_311296 : BitSieve.Slice trialDivisors layout 61 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_327680 : BitSieve.Slice trialDivisors layout 61 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_344064 : BitSieve.Slice trialDivisors layout 61 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_360448 : BitSieve.Slice trialDivisors layout 61 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_376832 : BitSieve.Slice trialDivisors layout 61 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_393216 : BitSieve.Slice trialDivisors layout 61 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_409600 : BitSieve.Slice trialDivisors layout 61 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_425984 : BitSieve.Slice trialDivisors layout 61 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_442368 : BitSieve.Slice trialDivisors layout 61 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_458752 : BitSieve.Slice trialDivisors layout 61 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice61_475136 : BitSieve.Slice trialDivisors layout 61 475136 4378 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask61 : layout.CheckedRange 61 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 479514) (by decide +kernel) ((((slice61_0.append (slice61_16384.append slice61_32768)).append ((slice61_49152.append slice61_65536).append (slice61_81920.append slice61_98304))).append (((slice61_114688.append slice61_131072).append (slice61_147456.append slice61_163840)).append ((slice61_180224.append slice61_196608).append (slice61_212992.append slice61_229376)))).append (((slice61_245760.append (slice61_262144.append slice61_278528)).append ((slice61_294912.append slice61_311296).append (slice61_327680.append slice61_344064))).append (((slice61_360448.append slice61_376832).append (slice61_393216.append slice61_409600)).append ((slice61_425984.append slice61_442368).append (slice61_458752.append slice61_475136)))))

private theorem slice62_0 : BitSieve.Slice trialDivisors layout 62 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_16384 : BitSieve.Slice trialDivisors layout 62 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_32768 : BitSieve.Slice trialDivisors layout 62 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_49152 : BitSieve.Slice trialDivisors layout 62 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_65536 : BitSieve.Slice trialDivisors layout 62 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_81920 : BitSieve.Slice trialDivisors layout 62 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_98304 : BitSieve.Slice trialDivisors layout 62 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_114688 : BitSieve.Slice trialDivisors layout 62 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_131072 : BitSieve.Slice trialDivisors layout 62 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_147456 : BitSieve.Slice trialDivisors layout 62 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_163840 : BitSieve.Slice trialDivisors layout 62 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_180224 : BitSieve.Slice trialDivisors layout 62 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_196608 : BitSieve.Slice trialDivisors layout 62 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_212992 : BitSieve.Slice trialDivisors layout 62 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_229376 : BitSieve.Slice trialDivisors layout 62 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_245760 : BitSieve.Slice trialDivisors layout 62 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_262144 : BitSieve.Slice trialDivisors layout 62 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_278528 : BitSieve.Slice trialDivisors layout 62 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_294912 : BitSieve.Slice trialDivisors layout 62 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_311296 : BitSieve.Slice trialDivisors layout 62 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_327680 : BitSieve.Slice trialDivisors layout 62 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_344064 : BitSieve.Slice trialDivisors layout 62 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_360448 : BitSieve.Slice trialDivisors layout 62 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_376832 : BitSieve.Slice trialDivisors layout 62 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_393216 : BitSieve.Slice trialDivisors layout 62 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_409600 : BitSieve.Slice trialDivisors layout 62 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_425984 : BitSieve.Slice trialDivisors layout 62 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_442368 : BitSieve.Slice trialDivisors layout 62 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_458752 : BitSieve.Slice trialDivisors layout 62 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice62_475136 : BitSieve.Slice trialDivisors layout 62 475136 4857 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask62 : layout.CheckedRange 62 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 479993) (by decide +kernel) ((((slice62_0.append (slice62_16384.append slice62_32768)).append ((slice62_49152.append slice62_65536).append (slice62_81920.append slice62_98304))).append (((slice62_114688.append slice62_131072).append (slice62_147456.append slice62_163840)).append ((slice62_180224.append slice62_196608).append (slice62_212992.append slice62_229376)))).append (((slice62_245760.append (slice62_262144.append slice62_278528)).append ((slice62_294912.append slice62_311296).append (slice62_327680.append slice62_344064))).append (((slice62_360448.append slice62_376832).append (slice62_393216.append slice62_409600)).append ((slice62_425984.append slice62_442368).append (slice62_458752.append slice62_475136)))))

private theorem slice63_0 : BitSieve.Slice trialDivisors layout 63 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_16384 : BitSieve.Slice trialDivisors layout 63 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_32768 : BitSieve.Slice trialDivisors layout 63 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_49152 : BitSieve.Slice trialDivisors layout 63 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_65536 : BitSieve.Slice trialDivisors layout 63 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_81920 : BitSieve.Slice trialDivisors layout 63 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_98304 : BitSieve.Slice trialDivisors layout 63 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_114688 : BitSieve.Slice trialDivisors layout 63 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_131072 : BitSieve.Slice trialDivisors layout 63 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_147456 : BitSieve.Slice trialDivisors layout 63 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_163840 : BitSieve.Slice trialDivisors layout 63 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_180224 : BitSieve.Slice trialDivisors layout 63 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_196608 : BitSieve.Slice trialDivisors layout 63 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_212992 : BitSieve.Slice trialDivisors layout 63 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_229376 : BitSieve.Slice trialDivisors layout 63 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_245760 : BitSieve.Slice trialDivisors layout 63 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_262144 : BitSieve.Slice trialDivisors layout 63 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_278528 : BitSieve.Slice trialDivisors layout 63 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_294912 : BitSieve.Slice trialDivisors layout 63 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_311296 : BitSieve.Slice trialDivisors layout 63 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_327680 : BitSieve.Slice trialDivisors layout 63 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_344064 : BitSieve.Slice trialDivisors layout 63 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_360448 : BitSieve.Slice trialDivisors layout 63 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_376832 : BitSieve.Slice trialDivisors layout 63 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_393216 : BitSieve.Slice trialDivisors layout 63 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_409600 : BitSieve.Slice trialDivisors layout 63 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_425984 : BitSieve.Slice trialDivisors layout 63 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_442368 : BitSieve.Slice trialDivisors layout 63 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_458752 : BitSieve.Slice trialDivisors layout 63 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice63_475136 : BitSieve.Slice trialDivisors layout 63 475136 5338 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask63 : layout.CheckedRange 63 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 480474) (by decide +kernel) ((((slice63_0.append (slice63_16384.append slice63_32768)).append ((slice63_49152.append slice63_65536).append (slice63_81920.append slice63_98304))).append (((slice63_114688.append slice63_131072).append (slice63_147456.append slice63_163840)).append ((slice63_180224.append slice63_196608).append (slice63_212992.append slice63_229376)))).append (((slice63_245760.append (slice63_262144.append slice63_278528)).append ((slice63_294912.append slice63_311296).append (slice63_327680.append slice63_344064))).append (((slice63_360448.append slice63_376832).append (slice63_393216.append slice63_409600)).append ((slice63_425984.append slice63_442368).append (slice63_458752.append slice63_475136)))))

theorem windowRange56 : layout.CheckedRange 56 8 :=
  (((mask56.append mask57).append (mask58.append mask59)).append ((mask60.append mask61).append (mask62.append mask63)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart29
