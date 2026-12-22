module

public import Supplement.SelectedHistogramPrimePart29Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart29

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice88_0 : BitSieve.Slice trialDivisors layout 88 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_16384 : BitSieve.Slice trialDivisors layout 88 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_32768 : BitSieve.Slice trialDivisors layout 88 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_49152 : BitSieve.Slice trialDivisors layout 88 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_65536 : BitSieve.Slice trialDivisors layout 88 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_81920 : BitSieve.Slice trialDivisors layout 88 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_98304 : BitSieve.Slice trialDivisors layout 88 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_114688 : BitSieve.Slice trialDivisors layout 88 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_131072 : BitSieve.Slice trialDivisors layout 88 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_147456 : BitSieve.Slice trialDivisors layout 88 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_163840 : BitSieve.Slice trialDivisors layout 88 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_180224 : BitSieve.Slice trialDivisors layout 88 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_196608 : BitSieve.Slice trialDivisors layout 88 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_212992 : BitSieve.Slice trialDivisors layout 88 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_229376 : BitSieve.Slice trialDivisors layout 88 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_245760 : BitSieve.Slice trialDivisors layout 88 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_262144 : BitSieve.Slice trialDivisors layout 88 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_278528 : BitSieve.Slice trialDivisors layout 88 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_294912 : BitSieve.Slice trialDivisors layout 88 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_311296 : BitSieve.Slice trialDivisors layout 88 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_327680 : BitSieve.Slice trialDivisors layout 88 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_344064 : BitSieve.Slice trialDivisors layout 88 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_360448 : BitSieve.Slice trialDivisors layout 88 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_376832 : BitSieve.Slice trialDivisors layout 88 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_393216 : BitSieve.Slice trialDivisors layout 88 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_409600 : BitSieve.Slice trialDivisors layout 88 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_425984 : BitSieve.Slice trialDivisors layout 88 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_442368 : BitSieve.Slice trialDivisors layout 88 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_458752 : BitSieve.Slice trialDivisors layout 88 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_475136 : BitSieve.Slice trialDivisors layout 88 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice88_491520 : BitSieve.Slice trialDivisors layout 88 491520 1111 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask88 : layout.CheckedRange 88 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 492631) (by decide +kernel) ((((slice88_0.append (slice88_16384.append slice88_32768)).append ((slice88_49152.append slice88_65536).append (slice88_81920.append slice88_98304))).append (((slice88_114688.append slice88_131072).append (slice88_147456.append slice88_163840)).append ((slice88_180224.append slice88_196608).append (slice88_212992.append slice88_229376)))).append ((((slice88_245760.append slice88_262144).append (slice88_278528.append slice88_294912)).append ((slice88_311296.append slice88_327680).append (slice88_344064.append slice88_360448))).append (((slice88_376832.append slice88_393216).append (slice88_409600.append slice88_425984)).append ((slice88_442368.append slice88_458752).append (slice88_475136.append slice88_491520)))))

private theorem slice89_0 : BitSieve.Slice trialDivisors layout 89 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_16384 : BitSieve.Slice trialDivisors layout 89 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_32768 : BitSieve.Slice trialDivisors layout 89 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_49152 : BitSieve.Slice trialDivisors layout 89 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_65536 : BitSieve.Slice trialDivisors layout 89 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_81920 : BitSieve.Slice trialDivisors layout 89 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_98304 : BitSieve.Slice trialDivisors layout 89 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_114688 : BitSieve.Slice trialDivisors layout 89 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_131072 : BitSieve.Slice trialDivisors layout 89 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_147456 : BitSieve.Slice trialDivisors layout 89 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_163840 : BitSieve.Slice trialDivisors layout 89 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_180224 : BitSieve.Slice trialDivisors layout 89 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_196608 : BitSieve.Slice trialDivisors layout 89 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_212992 : BitSieve.Slice trialDivisors layout 89 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_229376 : BitSieve.Slice trialDivisors layout 89 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_245760 : BitSieve.Slice trialDivisors layout 89 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_262144 : BitSieve.Slice trialDivisors layout 89 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_278528 : BitSieve.Slice trialDivisors layout 89 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_294912 : BitSieve.Slice trialDivisors layout 89 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_311296 : BitSieve.Slice trialDivisors layout 89 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_327680 : BitSieve.Slice trialDivisors layout 89 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_344064 : BitSieve.Slice trialDivisors layout 89 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_360448 : BitSieve.Slice trialDivisors layout 89 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_376832 : BitSieve.Slice trialDivisors layout 89 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_393216 : BitSieve.Slice trialDivisors layout 89 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_409600 : BitSieve.Slice trialDivisors layout 89 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_425984 : BitSieve.Slice trialDivisors layout 89 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_442368 : BitSieve.Slice trialDivisors layout 89 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_458752 : BitSieve.Slice trialDivisors layout 89 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_475136 : BitSieve.Slice trialDivisors layout 89 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice89_491520 : BitSieve.Slice trialDivisors layout 89 491520 1604 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask89 : layout.CheckedRange 89 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 493124) (by decide +kernel) ((((slice89_0.append (slice89_16384.append slice89_32768)).append ((slice89_49152.append slice89_65536).append (slice89_81920.append slice89_98304))).append (((slice89_114688.append slice89_131072).append (slice89_147456.append slice89_163840)).append ((slice89_180224.append slice89_196608).append (slice89_212992.append slice89_229376)))).append ((((slice89_245760.append slice89_262144).append (slice89_278528.append slice89_294912)).append ((slice89_311296.append slice89_327680).append (slice89_344064.append slice89_360448))).append (((slice89_376832.append slice89_393216).append (slice89_409600.append slice89_425984)).append ((slice89_442368.append slice89_458752).append (slice89_475136.append slice89_491520)))))

private theorem slice90_0 : BitSieve.Slice trialDivisors layout 90 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_16384 : BitSieve.Slice trialDivisors layout 90 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_32768 : BitSieve.Slice trialDivisors layout 90 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_49152 : BitSieve.Slice trialDivisors layout 90 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_65536 : BitSieve.Slice trialDivisors layout 90 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_81920 : BitSieve.Slice trialDivisors layout 90 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_98304 : BitSieve.Slice trialDivisors layout 90 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_114688 : BitSieve.Slice trialDivisors layout 90 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_131072 : BitSieve.Slice trialDivisors layout 90 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_147456 : BitSieve.Slice trialDivisors layout 90 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_163840 : BitSieve.Slice trialDivisors layout 90 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_180224 : BitSieve.Slice trialDivisors layout 90 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_196608 : BitSieve.Slice trialDivisors layout 90 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_212992 : BitSieve.Slice trialDivisors layout 90 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_229376 : BitSieve.Slice trialDivisors layout 90 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_245760 : BitSieve.Slice trialDivisors layout 90 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_262144 : BitSieve.Slice trialDivisors layout 90 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_278528 : BitSieve.Slice trialDivisors layout 90 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_294912 : BitSieve.Slice trialDivisors layout 90 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_311296 : BitSieve.Slice trialDivisors layout 90 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_327680 : BitSieve.Slice trialDivisors layout 90 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_344064 : BitSieve.Slice trialDivisors layout 90 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_360448 : BitSieve.Slice trialDivisors layout 90 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_376832 : BitSieve.Slice trialDivisors layout 90 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_393216 : BitSieve.Slice trialDivisors layout 90 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_409600 : BitSieve.Slice trialDivisors layout 90 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_425984 : BitSieve.Slice trialDivisors layout 90 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_442368 : BitSieve.Slice trialDivisors layout 90 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_458752 : BitSieve.Slice trialDivisors layout 90 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_475136 : BitSieve.Slice trialDivisors layout 90 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice90_491520 : BitSieve.Slice trialDivisors layout 90 491520 2096 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask90 : layout.CheckedRange 90 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 493616) (by decide +kernel) ((((slice90_0.append (slice90_16384.append slice90_32768)).append ((slice90_49152.append slice90_65536).append (slice90_81920.append slice90_98304))).append (((slice90_114688.append slice90_131072).append (slice90_147456.append slice90_163840)).append ((slice90_180224.append slice90_196608).append (slice90_212992.append slice90_229376)))).append ((((slice90_245760.append slice90_262144).append (slice90_278528.append slice90_294912)).append ((slice90_311296.append slice90_327680).append (slice90_344064.append slice90_360448))).append (((slice90_376832.append slice90_393216).append (slice90_409600.append slice90_425984)).append ((slice90_442368.append slice90_458752).append (slice90_475136.append slice90_491520)))))

private theorem slice91_0 : BitSieve.Slice trialDivisors layout 91 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_16384 : BitSieve.Slice trialDivisors layout 91 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_32768 : BitSieve.Slice trialDivisors layout 91 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_49152 : BitSieve.Slice trialDivisors layout 91 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_65536 : BitSieve.Slice trialDivisors layout 91 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_81920 : BitSieve.Slice trialDivisors layout 91 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_98304 : BitSieve.Slice trialDivisors layout 91 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_114688 : BitSieve.Slice trialDivisors layout 91 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_131072 : BitSieve.Slice trialDivisors layout 91 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_147456 : BitSieve.Slice trialDivisors layout 91 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_163840 : BitSieve.Slice trialDivisors layout 91 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_180224 : BitSieve.Slice trialDivisors layout 91 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_196608 : BitSieve.Slice trialDivisors layout 91 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_212992 : BitSieve.Slice trialDivisors layout 91 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_229376 : BitSieve.Slice trialDivisors layout 91 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_245760 : BitSieve.Slice trialDivisors layout 91 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_262144 : BitSieve.Slice trialDivisors layout 91 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_278528 : BitSieve.Slice trialDivisors layout 91 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_294912 : BitSieve.Slice trialDivisors layout 91 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_311296 : BitSieve.Slice trialDivisors layout 91 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_327680 : BitSieve.Slice trialDivisors layout 91 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_344064 : BitSieve.Slice trialDivisors layout 91 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_360448 : BitSieve.Slice trialDivisors layout 91 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_376832 : BitSieve.Slice trialDivisors layout 91 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_393216 : BitSieve.Slice trialDivisors layout 91 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_409600 : BitSieve.Slice trialDivisors layout 91 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_425984 : BitSieve.Slice trialDivisors layout 91 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_442368 : BitSieve.Slice trialDivisors layout 91 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_458752 : BitSieve.Slice trialDivisors layout 91 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_475136 : BitSieve.Slice trialDivisors layout 91 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice91_491520 : BitSieve.Slice trialDivisors layout 91 491520 2590 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask91 : layout.CheckedRange 91 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 494110) (by decide +kernel) ((((slice91_0.append (slice91_16384.append slice91_32768)).append ((slice91_49152.append slice91_65536).append (slice91_81920.append slice91_98304))).append (((slice91_114688.append slice91_131072).append (slice91_147456.append slice91_163840)).append ((slice91_180224.append slice91_196608).append (slice91_212992.append slice91_229376)))).append ((((slice91_245760.append slice91_262144).append (slice91_278528.append slice91_294912)).append ((slice91_311296.append slice91_327680).append (slice91_344064.append slice91_360448))).append (((slice91_376832.append slice91_393216).append (slice91_409600.append slice91_425984)).append ((slice91_442368.append slice91_458752).append (slice91_475136.append slice91_491520)))))

private theorem slice92_0 : BitSieve.Slice trialDivisors layout 92 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_16384 : BitSieve.Slice trialDivisors layout 92 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_32768 : BitSieve.Slice trialDivisors layout 92 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_49152 : BitSieve.Slice trialDivisors layout 92 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_65536 : BitSieve.Slice trialDivisors layout 92 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_81920 : BitSieve.Slice trialDivisors layout 92 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_98304 : BitSieve.Slice trialDivisors layout 92 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_114688 : BitSieve.Slice trialDivisors layout 92 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_131072 : BitSieve.Slice trialDivisors layout 92 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_147456 : BitSieve.Slice trialDivisors layout 92 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_163840 : BitSieve.Slice trialDivisors layout 92 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_180224 : BitSieve.Slice trialDivisors layout 92 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_196608 : BitSieve.Slice trialDivisors layout 92 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_212992 : BitSieve.Slice trialDivisors layout 92 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_229376 : BitSieve.Slice trialDivisors layout 92 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_245760 : BitSieve.Slice trialDivisors layout 92 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_262144 : BitSieve.Slice trialDivisors layout 92 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_278528 : BitSieve.Slice trialDivisors layout 92 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_294912 : BitSieve.Slice trialDivisors layout 92 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_311296 : BitSieve.Slice trialDivisors layout 92 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_327680 : BitSieve.Slice trialDivisors layout 92 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_344064 : BitSieve.Slice trialDivisors layout 92 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_360448 : BitSieve.Slice trialDivisors layout 92 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_376832 : BitSieve.Slice trialDivisors layout 92 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_393216 : BitSieve.Slice trialDivisors layout 92 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_409600 : BitSieve.Slice trialDivisors layout 92 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_425984 : BitSieve.Slice trialDivisors layout 92 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_442368 : BitSieve.Slice trialDivisors layout 92 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_458752 : BitSieve.Slice trialDivisors layout 92 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_475136 : BitSieve.Slice trialDivisors layout 92 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice92_491520 : BitSieve.Slice trialDivisors layout 92 491520 3085 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask92 : layout.CheckedRange 92 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 494605) (by decide +kernel) ((((slice92_0.append (slice92_16384.append slice92_32768)).append ((slice92_49152.append slice92_65536).append (slice92_81920.append slice92_98304))).append (((slice92_114688.append slice92_131072).append (slice92_147456.append slice92_163840)).append ((slice92_180224.append slice92_196608).append (slice92_212992.append slice92_229376)))).append ((((slice92_245760.append slice92_262144).append (slice92_278528.append slice92_294912)).append ((slice92_311296.append slice92_327680).append (slice92_344064.append slice92_360448))).append (((slice92_376832.append slice92_393216).append (slice92_409600.append slice92_425984)).append ((slice92_442368.append slice92_458752).append (slice92_475136.append slice92_491520)))))

private theorem slice93_0 : BitSieve.Slice trialDivisors layout 93 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_16384 : BitSieve.Slice trialDivisors layout 93 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_32768 : BitSieve.Slice trialDivisors layout 93 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_49152 : BitSieve.Slice trialDivisors layout 93 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_65536 : BitSieve.Slice trialDivisors layout 93 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_81920 : BitSieve.Slice trialDivisors layout 93 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_98304 : BitSieve.Slice trialDivisors layout 93 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_114688 : BitSieve.Slice trialDivisors layout 93 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_131072 : BitSieve.Slice trialDivisors layout 93 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_147456 : BitSieve.Slice trialDivisors layout 93 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_163840 : BitSieve.Slice trialDivisors layout 93 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_180224 : BitSieve.Slice trialDivisors layout 93 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_196608 : BitSieve.Slice trialDivisors layout 93 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_212992 : BitSieve.Slice trialDivisors layout 93 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_229376 : BitSieve.Slice trialDivisors layout 93 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_245760 : BitSieve.Slice trialDivisors layout 93 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_262144 : BitSieve.Slice trialDivisors layout 93 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_278528 : BitSieve.Slice trialDivisors layout 93 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_294912 : BitSieve.Slice trialDivisors layout 93 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_311296 : BitSieve.Slice trialDivisors layout 93 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_327680 : BitSieve.Slice trialDivisors layout 93 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_344064 : BitSieve.Slice trialDivisors layout 93 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_360448 : BitSieve.Slice trialDivisors layout 93 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_376832 : BitSieve.Slice trialDivisors layout 93 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_393216 : BitSieve.Slice trialDivisors layout 93 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_409600 : BitSieve.Slice trialDivisors layout 93 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_425984 : BitSieve.Slice trialDivisors layout 93 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_442368 : BitSieve.Slice trialDivisors layout 93 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_458752 : BitSieve.Slice trialDivisors layout 93 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_475136 : BitSieve.Slice trialDivisors layout 93 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice93_491520 : BitSieve.Slice trialDivisors layout 93 491520 3579 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask93 : layout.CheckedRange 93 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 495099) (by decide +kernel) ((((slice93_0.append (slice93_16384.append slice93_32768)).append ((slice93_49152.append slice93_65536).append (slice93_81920.append slice93_98304))).append (((slice93_114688.append slice93_131072).append (slice93_147456.append slice93_163840)).append ((slice93_180224.append slice93_196608).append (slice93_212992.append slice93_229376)))).append ((((slice93_245760.append slice93_262144).append (slice93_278528.append slice93_294912)).append ((slice93_311296.append slice93_327680).append (slice93_344064.append slice93_360448))).append (((slice93_376832.append slice93_393216).append (slice93_409600.append slice93_425984)).append ((slice93_442368.append slice93_458752).append (slice93_475136.append slice93_491520)))))

private theorem slice94_0 : BitSieve.Slice trialDivisors layout 94 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_16384 : BitSieve.Slice trialDivisors layout 94 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_32768 : BitSieve.Slice trialDivisors layout 94 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_49152 : BitSieve.Slice trialDivisors layout 94 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_65536 : BitSieve.Slice trialDivisors layout 94 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_81920 : BitSieve.Slice trialDivisors layout 94 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_98304 : BitSieve.Slice trialDivisors layout 94 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_114688 : BitSieve.Slice trialDivisors layout 94 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_131072 : BitSieve.Slice trialDivisors layout 94 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_147456 : BitSieve.Slice trialDivisors layout 94 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_163840 : BitSieve.Slice trialDivisors layout 94 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_180224 : BitSieve.Slice trialDivisors layout 94 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_196608 : BitSieve.Slice trialDivisors layout 94 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_212992 : BitSieve.Slice trialDivisors layout 94 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_229376 : BitSieve.Slice trialDivisors layout 94 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_245760 : BitSieve.Slice trialDivisors layout 94 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_262144 : BitSieve.Slice trialDivisors layout 94 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_278528 : BitSieve.Slice trialDivisors layout 94 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_294912 : BitSieve.Slice trialDivisors layout 94 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_311296 : BitSieve.Slice trialDivisors layout 94 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_327680 : BitSieve.Slice trialDivisors layout 94 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_344064 : BitSieve.Slice trialDivisors layout 94 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_360448 : BitSieve.Slice trialDivisors layout 94 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_376832 : BitSieve.Slice trialDivisors layout 94 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_393216 : BitSieve.Slice trialDivisors layout 94 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_409600 : BitSieve.Slice trialDivisors layout 94 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_425984 : BitSieve.Slice trialDivisors layout 94 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_442368 : BitSieve.Slice trialDivisors layout 94 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_458752 : BitSieve.Slice trialDivisors layout 94 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_475136 : BitSieve.Slice trialDivisors layout 94 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice94_491520 : BitSieve.Slice trialDivisors layout 94 491520 4074 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask94 : layout.CheckedRange 94 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 495594) (by decide +kernel) ((((slice94_0.append (slice94_16384.append slice94_32768)).append ((slice94_49152.append slice94_65536).append (slice94_81920.append slice94_98304))).append (((slice94_114688.append slice94_131072).append (slice94_147456.append slice94_163840)).append ((slice94_180224.append slice94_196608).append (slice94_212992.append slice94_229376)))).append ((((slice94_245760.append slice94_262144).append (slice94_278528.append slice94_294912)).append ((slice94_311296.append slice94_327680).append (slice94_344064.append slice94_360448))).append (((slice94_376832.append slice94_393216).append (slice94_409600.append slice94_425984)).append ((slice94_442368.append slice94_458752).append (slice94_475136.append slice94_491520)))))

private theorem slice95_0 : BitSieve.Slice trialDivisors layout 95 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_16384 : BitSieve.Slice trialDivisors layout 95 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_32768 : BitSieve.Slice trialDivisors layout 95 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_49152 : BitSieve.Slice trialDivisors layout 95 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_65536 : BitSieve.Slice trialDivisors layout 95 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_81920 : BitSieve.Slice trialDivisors layout 95 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_98304 : BitSieve.Slice trialDivisors layout 95 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_114688 : BitSieve.Slice trialDivisors layout 95 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_131072 : BitSieve.Slice trialDivisors layout 95 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_147456 : BitSieve.Slice trialDivisors layout 95 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_163840 : BitSieve.Slice trialDivisors layout 95 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_180224 : BitSieve.Slice trialDivisors layout 95 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_196608 : BitSieve.Slice trialDivisors layout 95 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_212992 : BitSieve.Slice trialDivisors layout 95 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_229376 : BitSieve.Slice trialDivisors layout 95 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_245760 : BitSieve.Slice trialDivisors layout 95 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_262144 : BitSieve.Slice trialDivisors layout 95 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_278528 : BitSieve.Slice trialDivisors layout 95 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_294912 : BitSieve.Slice trialDivisors layout 95 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_311296 : BitSieve.Slice trialDivisors layout 95 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_327680 : BitSieve.Slice trialDivisors layout 95 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_344064 : BitSieve.Slice trialDivisors layout 95 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_360448 : BitSieve.Slice trialDivisors layout 95 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_376832 : BitSieve.Slice trialDivisors layout 95 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_393216 : BitSieve.Slice trialDivisors layout 95 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_409600 : BitSieve.Slice trialDivisors layout 95 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_425984 : BitSieve.Slice trialDivisors layout 95 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_442368 : BitSieve.Slice trialDivisors layout 95 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_458752 : BitSieve.Slice trialDivisors layout 95 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_475136 : BitSieve.Slice trialDivisors layout 95 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice95_491520 : BitSieve.Slice trialDivisors layout 95 491520 4569 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask95 : layout.CheckedRange 95 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 496089) (by decide +kernel) ((((slice95_0.append (slice95_16384.append slice95_32768)).append ((slice95_49152.append slice95_65536).append (slice95_81920.append slice95_98304))).append (((slice95_114688.append slice95_131072).append (slice95_147456.append slice95_163840)).append ((slice95_180224.append slice95_196608).append (slice95_212992.append slice95_229376)))).append ((((slice95_245760.append slice95_262144).append (slice95_278528.append slice95_294912)).append ((slice95_311296.append slice95_327680).append (slice95_344064.append slice95_360448))).append (((slice95_376832.append slice95_393216).append (slice95_409600.append slice95_425984)).append ((slice95_442368.append slice95_458752).append (slice95_475136.append slice95_491520)))))

theorem windowRange88 : layout.CheckedRange 88 8 :=
  (((mask88.append mask89).append (mask90.append mask91)).append ((mask92.append mask93).append (mask94.append mask95)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart29
