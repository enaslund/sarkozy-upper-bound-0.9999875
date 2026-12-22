module

public import Supplement.SelectedHistogramPrimePart29Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart29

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

private theorem slice112_196608 : BitSieve.Slice trialDivisors layout 112 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_212992 : BitSieve.Slice trialDivisors layout 112 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_229376 : BitSieve.Slice trialDivisors layout 112 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_245760 : BitSieve.Slice trialDivisors layout 112 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_262144 : BitSieve.Slice trialDivisors layout 112 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_278528 : BitSieve.Slice trialDivisors layout 112 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_294912 : BitSieve.Slice trialDivisors layout 112 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_311296 : BitSieve.Slice trialDivisors layout 112 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_327680 : BitSieve.Slice trialDivisors layout 112 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_344064 : BitSieve.Slice trialDivisors layout 112 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_360448 : BitSieve.Slice trialDivisors layout 112 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_376832 : BitSieve.Slice trialDivisors layout 112 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_393216 : BitSieve.Slice trialDivisors layout 112 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_409600 : BitSieve.Slice trialDivisors layout 112 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_425984 : BitSieve.Slice trialDivisors layout 112 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_442368 : BitSieve.Slice trialDivisors layout 112 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_458752 : BitSieve.Slice trialDivisors layout 112 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_475136 : BitSieve.Slice trialDivisors layout 112 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice112_491520 : BitSieve.Slice trialDivisors layout 112 491520 13071 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask112 : layout.CheckedRange 112 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 504591) (by decide +kernel) ((((slice112_0.append (slice112_16384.append slice112_32768)).append ((slice112_49152.append slice112_65536).append (slice112_81920.append slice112_98304))).append (((slice112_114688.append slice112_131072).append (slice112_147456.append slice112_163840)).append ((slice112_180224.append slice112_196608).append (slice112_212992.append slice112_229376)))).append ((((slice112_245760.append slice112_262144).append (slice112_278528.append slice112_294912)).append ((slice112_311296.append slice112_327680).append (slice112_344064.append slice112_360448))).append (((slice112_376832.append slice112_393216).append (slice112_409600.append slice112_425984)).append ((slice112_442368.append slice112_458752).append (slice112_475136.append slice112_491520)))))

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

private theorem slice113_196608 : BitSieve.Slice trialDivisors layout 113 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_212992 : BitSieve.Slice trialDivisors layout 113 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_229376 : BitSieve.Slice trialDivisors layout 113 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_245760 : BitSieve.Slice trialDivisors layout 113 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_262144 : BitSieve.Slice trialDivisors layout 113 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_278528 : BitSieve.Slice trialDivisors layout 113 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_294912 : BitSieve.Slice trialDivisors layout 113 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_311296 : BitSieve.Slice trialDivisors layout 113 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_327680 : BitSieve.Slice trialDivisors layout 113 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_344064 : BitSieve.Slice trialDivisors layout 113 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_360448 : BitSieve.Slice trialDivisors layout 113 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_376832 : BitSieve.Slice trialDivisors layout 113 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_393216 : BitSieve.Slice trialDivisors layout 113 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_409600 : BitSieve.Slice trialDivisors layout 113 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_425984 : BitSieve.Slice trialDivisors layout 113 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_442368 : BitSieve.Slice trialDivisors layout 113 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_458752 : BitSieve.Slice trialDivisors layout 113 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_475136 : BitSieve.Slice trialDivisors layout 113 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice113_491520 : BitSieve.Slice trialDivisors layout 113 491520 13576 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask113 : layout.CheckedRange 113 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 505096) (by decide +kernel) ((((slice113_0.append (slice113_16384.append slice113_32768)).append ((slice113_49152.append slice113_65536).append (slice113_81920.append slice113_98304))).append (((slice113_114688.append slice113_131072).append (slice113_147456.append slice113_163840)).append ((slice113_180224.append slice113_196608).append (slice113_212992.append slice113_229376)))).append ((((slice113_245760.append slice113_262144).append (slice113_278528.append slice113_294912)).append ((slice113_311296.append slice113_327680).append (slice113_344064.append slice113_360448))).append (((slice113_376832.append slice113_393216).append (slice113_409600.append slice113_425984)).append ((slice113_442368.append slice113_458752).append (slice113_475136.append slice113_491520)))))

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

private theorem slice114_196608 : BitSieve.Slice trialDivisors layout 114 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_212992 : BitSieve.Slice trialDivisors layout 114 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_229376 : BitSieve.Slice trialDivisors layout 114 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_245760 : BitSieve.Slice trialDivisors layout 114 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_262144 : BitSieve.Slice trialDivisors layout 114 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_278528 : BitSieve.Slice trialDivisors layout 114 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_294912 : BitSieve.Slice trialDivisors layout 114 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_311296 : BitSieve.Slice trialDivisors layout 114 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_327680 : BitSieve.Slice trialDivisors layout 114 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_344064 : BitSieve.Slice trialDivisors layout 114 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_360448 : BitSieve.Slice trialDivisors layout 114 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_376832 : BitSieve.Slice trialDivisors layout 114 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_393216 : BitSieve.Slice trialDivisors layout 114 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_409600 : BitSieve.Slice trialDivisors layout 114 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_425984 : BitSieve.Slice trialDivisors layout 114 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_442368 : BitSieve.Slice trialDivisors layout 114 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_458752 : BitSieve.Slice trialDivisors layout 114 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_475136 : BitSieve.Slice trialDivisors layout 114 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice114_491520 : BitSieve.Slice trialDivisors layout 114 491520 14080 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask114 : layout.CheckedRange 114 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 505600) (by decide +kernel) ((((slice114_0.append (slice114_16384.append slice114_32768)).append ((slice114_49152.append slice114_65536).append (slice114_81920.append slice114_98304))).append (((slice114_114688.append slice114_131072).append (slice114_147456.append slice114_163840)).append ((slice114_180224.append slice114_196608).append (slice114_212992.append slice114_229376)))).append ((((slice114_245760.append slice114_262144).append (slice114_278528.append slice114_294912)).append ((slice114_311296.append slice114_327680).append (slice114_344064.append slice114_360448))).append (((slice114_376832.append slice114_393216).append (slice114_409600.append slice114_425984)).append ((slice114_442368.append slice114_458752).append (slice114_475136.append slice114_491520)))))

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

private theorem slice115_196608 : BitSieve.Slice trialDivisors layout 115 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_212992 : BitSieve.Slice trialDivisors layout 115 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_229376 : BitSieve.Slice trialDivisors layout 115 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_245760 : BitSieve.Slice trialDivisors layout 115 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_262144 : BitSieve.Slice trialDivisors layout 115 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_278528 : BitSieve.Slice trialDivisors layout 115 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_294912 : BitSieve.Slice trialDivisors layout 115 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_311296 : BitSieve.Slice trialDivisors layout 115 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_327680 : BitSieve.Slice trialDivisors layout 115 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_344064 : BitSieve.Slice trialDivisors layout 115 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_360448 : BitSieve.Slice trialDivisors layout 115 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_376832 : BitSieve.Slice trialDivisors layout 115 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_393216 : BitSieve.Slice trialDivisors layout 115 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_409600 : BitSieve.Slice trialDivisors layout 115 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_425984 : BitSieve.Slice trialDivisors layout 115 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_442368 : BitSieve.Slice trialDivisors layout 115 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_458752 : BitSieve.Slice trialDivisors layout 115 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_475136 : BitSieve.Slice trialDivisors layout 115 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice115_491520 : BitSieve.Slice trialDivisors layout 115 491520 14586 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask115 : layout.CheckedRange 115 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 506106) (by decide +kernel) ((((slice115_0.append (slice115_16384.append slice115_32768)).append ((slice115_49152.append slice115_65536).append (slice115_81920.append slice115_98304))).append (((slice115_114688.append slice115_131072).append (slice115_147456.append slice115_163840)).append ((slice115_180224.append slice115_196608).append (slice115_212992.append slice115_229376)))).append ((((slice115_245760.append slice115_262144).append (slice115_278528.append slice115_294912)).append ((slice115_311296.append slice115_327680).append (slice115_344064.append slice115_360448))).append (((slice115_376832.append slice115_393216).append (slice115_409600.append slice115_425984)).append ((slice115_442368.append slice115_458752).append (slice115_475136.append slice115_491520)))))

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

private theorem slice116_196608 : BitSieve.Slice trialDivisors layout 116 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_212992 : BitSieve.Slice trialDivisors layout 116 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_229376 : BitSieve.Slice trialDivisors layout 116 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_245760 : BitSieve.Slice trialDivisors layout 116 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_262144 : BitSieve.Slice trialDivisors layout 116 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_278528 : BitSieve.Slice trialDivisors layout 116 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_294912 : BitSieve.Slice trialDivisors layout 116 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_311296 : BitSieve.Slice trialDivisors layout 116 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_327680 : BitSieve.Slice trialDivisors layout 116 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_344064 : BitSieve.Slice trialDivisors layout 116 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_360448 : BitSieve.Slice trialDivisors layout 116 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_376832 : BitSieve.Slice trialDivisors layout 116 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_393216 : BitSieve.Slice trialDivisors layout 116 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_409600 : BitSieve.Slice trialDivisors layout 116 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_425984 : BitSieve.Slice trialDivisors layout 116 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_442368 : BitSieve.Slice trialDivisors layout 116 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_458752 : BitSieve.Slice trialDivisors layout 116 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_475136 : BitSieve.Slice trialDivisors layout 116 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice116_491520 : BitSieve.Slice trialDivisors layout 116 491520 15093 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask116 : layout.CheckedRange 116 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 506613) (by decide +kernel) ((((slice116_0.append (slice116_16384.append slice116_32768)).append ((slice116_49152.append slice116_65536).append (slice116_81920.append slice116_98304))).append (((slice116_114688.append slice116_131072).append (slice116_147456.append slice116_163840)).append ((slice116_180224.append slice116_196608).append (slice116_212992.append slice116_229376)))).append ((((slice116_245760.append slice116_262144).append (slice116_278528.append slice116_294912)).append ((slice116_311296.append slice116_327680).append (slice116_344064.append slice116_360448))).append (((slice116_376832.append slice116_393216).append (slice116_409600.append slice116_425984)).append ((slice116_442368.append slice116_458752).append (slice116_475136.append slice116_491520)))))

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

private theorem slice117_212992 : BitSieve.Slice trialDivisors layout 117 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_229376 : BitSieve.Slice trialDivisors layout 117 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_245760 : BitSieve.Slice trialDivisors layout 117 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_262144 : BitSieve.Slice trialDivisors layout 117 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_278528 : BitSieve.Slice trialDivisors layout 117 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_294912 : BitSieve.Slice trialDivisors layout 117 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_311296 : BitSieve.Slice trialDivisors layout 117 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_327680 : BitSieve.Slice trialDivisors layout 117 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_344064 : BitSieve.Slice trialDivisors layout 117 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_360448 : BitSieve.Slice trialDivisors layout 117 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_376832 : BitSieve.Slice trialDivisors layout 117 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_393216 : BitSieve.Slice trialDivisors layout 117 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_409600 : BitSieve.Slice trialDivisors layout 117 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_425984 : BitSieve.Slice trialDivisors layout 117 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_442368 : BitSieve.Slice trialDivisors layout 117 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_458752 : BitSieve.Slice trialDivisors layout 117 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_475136 : BitSieve.Slice trialDivisors layout 117 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice117_491520 : BitSieve.Slice trialDivisors layout 117 491520 15599 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask117 : layout.CheckedRange 117 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 507119) (by decide +kernel) ((((slice117_0.append (slice117_16384.append slice117_32768)).append ((slice117_49152.append slice117_65536).append (slice117_81920.append slice117_98304))).append (((slice117_114688.append slice117_131072).append (slice117_147456.append slice117_163840)).append ((slice117_180224.append slice117_196608).append (slice117_212992.append slice117_229376)))).append ((((slice117_245760.append slice117_262144).append (slice117_278528.append slice117_294912)).append ((slice117_311296.append slice117_327680).append (slice117_344064.append slice117_360448))).append (((slice117_376832.append slice117_393216).append (slice117_409600.append slice117_425984)).append ((slice117_442368.append slice117_458752).append (slice117_475136.append slice117_491520)))))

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

private theorem slice118_212992 : BitSieve.Slice trialDivisors layout 118 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_229376 : BitSieve.Slice trialDivisors layout 118 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_245760 : BitSieve.Slice trialDivisors layout 118 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_262144 : BitSieve.Slice trialDivisors layout 118 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_278528 : BitSieve.Slice trialDivisors layout 118 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_294912 : BitSieve.Slice trialDivisors layout 118 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_311296 : BitSieve.Slice trialDivisors layout 118 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_327680 : BitSieve.Slice trialDivisors layout 118 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_344064 : BitSieve.Slice trialDivisors layout 118 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_360448 : BitSieve.Slice trialDivisors layout 118 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_376832 : BitSieve.Slice trialDivisors layout 118 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_393216 : BitSieve.Slice trialDivisors layout 118 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_409600 : BitSieve.Slice trialDivisors layout 118 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_425984 : BitSieve.Slice trialDivisors layout 118 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_442368 : BitSieve.Slice trialDivisors layout 118 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_458752 : BitSieve.Slice trialDivisors layout 118 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_475136 : BitSieve.Slice trialDivisors layout 118 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice118_491520 : BitSieve.Slice trialDivisors layout 118 491520 16106 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask118 : layout.CheckedRange 118 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 507626) (by decide +kernel) ((((slice118_0.append (slice118_16384.append slice118_32768)).append ((slice118_49152.append slice118_65536).append (slice118_81920.append slice118_98304))).append (((slice118_114688.append slice118_131072).append (slice118_147456.append slice118_163840)).append ((slice118_180224.append slice118_196608).append (slice118_212992.append slice118_229376)))).append ((((slice118_245760.append slice118_262144).append (slice118_278528.append slice118_294912)).append ((slice118_311296.append slice118_327680).append (slice118_344064.append slice118_360448))).append (((slice118_376832.append slice118_393216).append (slice118_409600.append slice118_425984)).append ((slice118_442368.append slice118_458752).append (slice118_475136.append slice118_491520)))))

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

private theorem slice119_212992 : BitSieve.Slice trialDivisors layout 119 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_229376 : BitSieve.Slice trialDivisors layout 119 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_245760 : BitSieve.Slice trialDivisors layout 119 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_262144 : BitSieve.Slice trialDivisors layout 119 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_278528 : BitSieve.Slice trialDivisors layout 119 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_294912 : BitSieve.Slice trialDivisors layout 119 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_311296 : BitSieve.Slice trialDivisors layout 119 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_327680 : BitSieve.Slice trialDivisors layout 119 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_344064 : BitSieve.Slice trialDivisors layout 119 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_360448 : BitSieve.Slice trialDivisors layout 119 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_376832 : BitSieve.Slice trialDivisors layout 119 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_393216 : BitSieve.Slice trialDivisors layout 119 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_409600 : BitSieve.Slice trialDivisors layout 119 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_425984 : BitSieve.Slice trialDivisors layout 119 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_442368 : BitSieve.Slice trialDivisors layout 119 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_458752 : BitSieve.Slice trialDivisors layout 119 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_475136 : BitSieve.Slice trialDivisors layout 119 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_491520 : BitSieve.Slice trialDivisors layout 119 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice119_507904 : BitSieve.Slice trialDivisors layout 119 507904 229 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask119 : layout.CheckedRange 119 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 508133) (by decide +kernel) (((((slice119_0.append slice119_16384).append (slice119_32768.append slice119_49152)).append ((slice119_65536.append slice119_81920).append (slice119_98304.append slice119_114688))).append (((slice119_131072.append slice119_147456).append (slice119_163840.append slice119_180224)).append ((slice119_196608.append slice119_212992).append (slice119_229376.append slice119_245760)))).append ((((slice119_262144.append slice119_278528).append (slice119_294912.append slice119_311296)).append ((slice119_327680.append slice119_344064).append (slice119_360448.append slice119_376832))).append (((slice119_393216.append slice119_409600).append (slice119_425984.append slice119_442368)).append ((slice119_458752.append slice119_475136).append (slice119_491520.append slice119_507904)))))

theorem windowRange112 : layout.CheckedRange 112 8 :=
  (((mask112.append mask113).append (mask114.append mask115)).append ((mask116.append mask117).append (mask118.append mask119)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart29
