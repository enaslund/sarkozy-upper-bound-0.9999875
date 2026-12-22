module

public import Supplement.SelectedHistogramPrimePart29Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart29

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice96_0 : BitSieve.Slice trialDivisors layout 96 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_16384 : BitSieve.Slice trialDivisors layout 96 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_32768 : BitSieve.Slice trialDivisors layout 96 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_49152 : BitSieve.Slice trialDivisors layout 96 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_65536 : BitSieve.Slice trialDivisors layout 96 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_81920 : BitSieve.Slice trialDivisors layout 96 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_98304 : BitSieve.Slice trialDivisors layout 96 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_114688 : BitSieve.Slice trialDivisors layout 96 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_131072 : BitSieve.Slice trialDivisors layout 96 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_147456 : BitSieve.Slice trialDivisors layout 96 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_163840 : BitSieve.Slice trialDivisors layout 96 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_180224 : BitSieve.Slice trialDivisors layout 96 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_196608 : BitSieve.Slice trialDivisors layout 96 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_212992 : BitSieve.Slice trialDivisors layout 96 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_229376 : BitSieve.Slice trialDivisors layout 96 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_245760 : BitSieve.Slice trialDivisors layout 96 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_262144 : BitSieve.Slice trialDivisors layout 96 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_278528 : BitSieve.Slice trialDivisors layout 96 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_294912 : BitSieve.Slice trialDivisors layout 96 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_311296 : BitSieve.Slice trialDivisors layout 96 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_327680 : BitSieve.Slice trialDivisors layout 96 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_344064 : BitSieve.Slice trialDivisors layout 96 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_360448 : BitSieve.Slice trialDivisors layout 96 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_376832 : BitSieve.Slice trialDivisors layout 96 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_393216 : BitSieve.Slice trialDivisors layout 96 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_409600 : BitSieve.Slice trialDivisors layout 96 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_425984 : BitSieve.Slice trialDivisors layout 96 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_442368 : BitSieve.Slice trialDivisors layout 96 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_458752 : BitSieve.Slice trialDivisors layout 96 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_475136 : BitSieve.Slice trialDivisors layout 96 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice96_491520 : BitSieve.Slice trialDivisors layout 96 491520 5066 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask96 : layout.CheckedRange 96 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 496586) (by decide +kernel) ((((slice96_0.append (slice96_16384.append slice96_32768)).append ((slice96_49152.append slice96_65536).append (slice96_81920.append slice96_98304))).append (((slice96_114688.append slice96_131072).append (slice96_147456.append slice96_163840)).append ((slice96_180224.append slice96_196608).append (slice96_212992.append slice96_229376)))).append ((((slice96_245760.append slice96_262144).append (slice96_278528.append slice96_294912)).append ((slice96_311296.append slice96_327680).append (slice96_344064.append slice96_360448))).append (((slice96_376832.append slice96_393216).append (slice96_409600.append slice96_425984)).append ((slice96_442368.append slice96_458752).append (slice96_475136.append slice96_491520)))))

private theorem slice97_0 : BitSieve.Slice trialDivisors layout 97 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_16384 : BitSieve.Slice trialDivisors layout 97 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_32768 : BitSieve.Slice trialDivisors layout 97 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_49152 : BitSieve.Slice trialDivisors layout 97 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_65536 : BitSieve.Slice trialDivisors layout 97 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_81920 : BitSieve.Slice trialDivisors layout 97 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_98304 : BitSieve.Slice trialDivisors layout 97 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_114688 : BitSieve.Slice trialDivisors layout 97 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_131072 : BitSieve.Slice trialDivisors layout 97 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_147456 : BitSieve.Slice trialDivisors layout 97 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_163840 : BitSieve.Slice trialDivisors layout 97 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_180224 : BitSieve.Slice trialDivisors layout 97 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_196608 : BitSieve.Slice trialDivisors layout 97 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_212992 : BitSieve.Slice trialDivisors layout 97 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_229376 : BitSieve.Slice trialDivisors layout 97 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_245760 : BitSieve.Slice trialDivisors layout 97 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_262144 : BitSieve.Slice trialDivisors layout 97 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_278528 : BitSieve.Slice trialDivisors layout 97 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_294912 : BitSieve.Slice trialDivisors layout 97 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_311296 : BitSieve.Slice trialDivisors layout 97 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_327680 : BitSieve.Slice trialDivisors layout 97 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_344064 : BitSieve.Slice trialDivisors layout 97 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_360448 : BitSieve.Slice trialDivisors layout 97 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_376832 : BitSieve.Slice trialDivisors layout 97 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_393216 : BitSieve.Slice trialDivisors layout 97 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_409600 : BitSieve.Slice trialDivisors layout 97 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_425984 : BitSieve.Slice trialDivisors layout 97 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_442368 : BitSieve.Slice trialDivisors layout 97 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_458752 : BitSieve.Slice trialDivisors layout 97 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_475136 : BitSieve.Slice trialDivisors layout 97 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice97_491520 : BitSieve.Slice trialDivisors layout 97 491520 5562 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask97 : layout.CheckedRange 97 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 497082) (by decide +kernel) ((((slice97_0.append (slice97_16384.append slice97_32768)).append ((slice97_49152.append slice97_65536).append (slice97_81920.append slice97_98304))).append (((slice97_114688.append slice97_131072).append (slice97_147456.append slice97_163840)).append ((slice97_180224.append slice97_196608).append (slice97_212992.append slice97_229376)))).append ((((slice97_245760.append slice97_262144).append (slice97_278528.append slice97_294912)).append ((slice97_311296.append slice97_327680).append (slice97_344064.append slice97_360448))).append (((slice97_376832.append slice97_393216).append (slice97_409600.append slice97_425984)).append ((slice97_442368.append slice97_458752).append (slice97_475136.append slice97_491520)))))

private theorem slice98_0 : BitSieve.Slice trialDivisors layout 98 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_16384 : BitSieve.Slice trialDivisors layout 98 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_32768 : BitSieve.Slice trialDivisors layout 98 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_49152 : BitSieve.Slice trialDivisors layout 98 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_65536 : BitSieve.Slice trialDivisors layout 98 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_81920 : BitSieve.Slice trialDivisors layout 98 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_98304 : BitSieve.Slice trialDivisors layout 98 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_114688 : BitSieve.Slice trialDivisors layout 98 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_131072 : BitSieve.Slice trialDivisors layout 98 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_147456 : BitSieve.Slice trialDivisors layout 98 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_163840 : BitSieve.Slice trialDivisors layout 98 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_180224 : BitSieve.Slice trialDivisors layout 98 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_196608 : BitSieve.Slice trialDivisors layout 98 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_212992 : BitSieve.Slice trialDivisors layout 98 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_229376 : BitSieve.Slice trialDivisors layout 98 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_245760 : BitSieve.Slice trialDivisors layout 98 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_262144 : BitSieve.Slice trialDivisors layout 98 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_278528 : BitSieve.Slice trialDivisors layout 98 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_294912 : BitSieve.Slice trialDivisors layout 98 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_311296 : BitSieve.Slice trialDivisors layout 98 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_327680 : BitSieve.Slice trialDivisors layout 98 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_344064 : BitSieve.Slice trialDivisors layout 98 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_360448 : BitSieve.Slice trialDivisors layout 98 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_376832 : BitSieve.Slice trialDivisors layout 98 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_393216 : BitSieve.Slice trialDivisors layout 98 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_409600 : BitSieve.Slice trialDivisors layout 98 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_425984 : BitSieve.Slice trialDivisors layout 98 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_442368 : BitSieve.Slice trialDivisors layout 98 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_458752 : BitSieve.Slice trialDivisors layout 98 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_475136 : BitSieve.Slice trialDivisors layout 98 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice98_491520 : BitSieve.Slice trialDivisors layout 98 491520 6060 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask98 : layout.CheckedRange 98 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 497580) (by decide +kernel) ((((slice98_0.append (slice98_16384.append slice98_32768)).append ((slice98_49152.append slice98_65536).append (slice98_81920.append slice98_98304))).append (((slice98_114688.append slice98_131072).append (slice98_147456.append slice98_163840)).append ((slice98_180224.append slice98_196608).append (slice98_212992.append slice98_229376)))).append ((((slice98_245760.append slice98_262144).append (slice98_278528.append slice98_294912)).append ((slice98_311296.append slice98_327680).append (slice98_344064.append slice98_360448))).append (((slice98_376832.append slice98_393216).append (slice98_409600.append slice98_425984)).append ((slice98_442368.append slice98_458752).append (slice98_475136.append slice98_491520)))))

private theorem slice99_0 : BitSieve.Slice trialDivisors layout 99 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_16384 : BitSieve.Slice trialDivisors layout 99 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_32768 : BitSieve.Slice trialDivisors layout 99 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_49152 : BitSieve.Slice trialDivisors layout 99 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_65536 : BitSieve.Slice trialDivisors layout 99 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_81920 : BitSieve.Slice trialDivisors layout 99 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_98304 : BitSieve.Slice trialDivisors layout 99 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_114688 : BitSieve.Slice trialDivisors layout 99 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_131072 : BitSieve.Slice trialDivisors layout 99 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_147456 : BitSieve.Slice trialDivisors layout 99 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_163840 : BitSieve.Slice trialDivisors layout 99 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_180224 : BitSieve.Slice trialDivisors layout 99 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_196608 : BitSieve.Slice trialDivisors layout 99 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_212992 : BitSieve.Slice trialDivisors layout 99 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_229376 : BitSieve.Slice trialDivisors layout 99 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_245760 : BitSieve.Slice trialDivisors layout 99 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_262144 : BitSieve.Slice trialDivisors layout 99 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_278528 : BitSieve.Slice trialDivisors layout 99 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_294912 : BitSieve.Slice trialDivisors layout 99 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_311296 : BitSieve.Slice trialDivisors layout 99 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_327680 : BitSieve.Slice trialDivisors layout 99 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_344064 : BitSieve.Slice trialDivisors layout 99 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_360448 : BitSieve.Slice trialDivisors layout 99 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_376832 : BitSieve.Slice trialDivisors layout 99 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_393216 : BitSieve.Slice trialDivisors layout 99 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_409600 : BitSieve.Slice trialDivisors layout 99 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_425984 : BitSieve.Slice trialDivisors layout 99 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_442368 : BitSieve.Slice trialDivisors layout 99 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_458752 : BitSieve.Slice trialDivisors layout 99 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_475136 : BitSieve.Slice trialDivisors layout 99 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice99_491520 : BitSieve.Slice trialDivisors layout 99 491520 6557 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask99 : layout.CheckedRange 99 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 498077) (by decide +kernel) ((((slice99_0.append (slice99_16384.append slice99_32768)).append ((slice99_49152.append slice99_65536).append (slice99_81920.append slice99_98304))).append (((slice99_114688.append slice99_131072).append (slice99_147456.append slice99_163840)).append ((slice99_180224.append slice99_196608).append (slice99_212992.append slice99_229376)))).append ((((slice99_245760.append slice99_262144).append (slice99_278528.append slice99_294912)).append ((slice99_311296.append slice99_327680).append (slice99_344064.append slice99_360448))).append (((slice99_376832.append slice99_393216).append (slice99_409600.append slice99_425984)).append ((slice99_442368.append slice99_458752).append (slice99_475136.append slice99_491520)))))

private theorem slice100_0 : BitSieve.Slice trialDivisors layout 100 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_16384 : BitSieve.Slice trialDivisors layout 100 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_32768 : BitSieve.Slice trialDivisors layout 100 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_49152 : BitSieve.Slice trialDivisors layout 100 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_65536 : BitSieve.Slice trialDivisors layout 100 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_81920 : BitSieve.Slice trialDivisors layout 100 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_98304 : BitSieve.Slice trialDivisors layout 100 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_114688 : BitSieve.Slice trialDivisors layout 100 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_131072 : BitSieve.Slice trialDivisors layout 100 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_147456 : BitSieve.Slice trialDivisors layout 100 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_163840 : BitSieve.Slice trialDivisors layout 100 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_180224 : BitSieve.Slice trialDivisors layout 100 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_196608 : BitSieve.Slice trialDivisors layout 100 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_212992 : BitSieve.Slice trialDivisors layout 100 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_229376 : BitSieve.Slice trialDivisors layout 100 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_245760 : BitSieve.Slice trialDivisors layout 100 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_262144 : BitSieve.Slice trialDivisors layout 100 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_278528 : BitSieve.Slice trialDivisors layout 100 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_294912 : BitSieve.Slice trialDivisors layout 100 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_311296 : BitSieve.Slice trialDivisors layout 100 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_327680 : BitSieve.Slice trialDivisors layout 100 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_344064 : BitSieve.Slice trialDivisors layout 100 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_360448 : BitSieve.Slice trialDivisors layout 100 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_376832 : BitSieve.Slice trialDivisors layout 100 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_393216 : BitSieve.Slice trialDivisors layout 100 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_409600 : BitSieve.Slice trialDivisors layout 100 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_425984 : BitSieve.Slice trialDivisors layout 100 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_442368 : BitSieve.Slice trialDivisors layout 100 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_458752 : BitSieve.Slice trialDivisors layout 100 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_475136 : BitSieve.Slice trialDivisors layout 100 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice100_491520 : BitSieve.Slice trialDivisors layout 100 491520 7055 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask100 : layout.CheckedRange 100 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 498575) (by decide +kernel) ((((slice100_0.append (slice100_16384.append slice100_32768)).append ((slice100_49152.append slice100_65536).append (slice100_81920.append slice100_98304))).append (((slice100_114688.append slice100_131072).append (slice100_147456.append slice100_163840)).append ((slice100_180224.append slice100_196608).append (slice100_212992.append slice100_229376)))).append ((((slice100_245760.append slice100_262144).append (slice100_278528.append slice100_294912)).append ((slice100_311296.append slice100_327680).append (slice100_344064.append slice100_360448))).append (((slice100_376832.append slice100_393216).append (slice100_409600.append slice100_425984)).append ((slice100_442368.append slice100_458752).append (slice100_475136.append slice100_491520)))))

private theorem slice101_0 : BitSieve.Slice trialDivisors layout 101 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_16384 : BitSieve.Slice trialDivisors layout 101 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_32768 : BitSieve.Slice trialDivisors layout 101 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_49152 : BitSieve.Slice trialDivisors layout 101 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_65536 : BitSieve.Slice trialDivisors layout 101 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_81920 : BitSieve.Slice trialDivisors layout 101 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_98304 : BitSieve.Slice trialDivisors layout 101 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_114688 : BitSieve.Slice trialDivisors layout 101 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_131072 : BitSieve.Slice trialDivisors layout 101 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_147456 : BitSieve.Slice trialDivisors layout 101 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_163840 : BitSieve.Slice trialDivisors layout 101 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_180224 : BitSieve.Slice trialDivisors layout 101 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_196608 : BitSieve.Slice trialDivisors layout 101 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_212992 : BitSieve.Slice trialDivisors layout 101 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_229376 : BitSieve.Slice trialDivisors layout 101 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_245760 : BitSieve.Slice trialDivisors layout 101 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_262144 : BitSieve.Slice trialDivisors layout 101 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_278528 : BitSieve.Slice trialDivisors layout 101 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_294912 : BitSieve.Slice trialDivisors layout 101 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_311296 : BitSieve.Slice trialDivisors layout 101 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_327680 : BitSieve.Slice trialDivisors layout 101 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_344064 : BitSieve.Slice trialDivisors layout 101 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_360448 : BitSieve.Slice trialDivisors layout 101 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_376832 : BitSieve.Slice trialDivisors layout 101 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_393216 : BitSieve.Slice trialDivisors layout 101 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_409600 : BitSieve.Slice trialDivisors layout 101 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_425984 : BitSieve.Slice trialDivisors layout 101 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_442368 : BitSieve.Slice trialDivisors layout 101 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_458752 : BitSieve.Slice trialDivisors layout 101 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_475136 : BitSieve.Slice trialDivisors layout 101 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice101_491520 : BitSieve.Slice trialDivisors layout 101 491520 7553 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask101 : layout.CheckedRange 101 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 499073) (by decide +kernel) ((((slice101_0.append (slice101_16384.append slice101_32768)).append ((slice101_49152.append slice101_65536).append (slice101_81920.append slice101_98304))).append (((slice101_114688.append slice101_131072).append (slice101_147456.append slice101_163840)).append ((slice101_180224.append slice101_196608).append (slice101_212992.append slice101_229376)))).append ((((slice101_245760.append slice101_262144).append (slice101_278528.append slice101_294912)).append ((slice101_311296.append slice101_327680).append (slice101_344064.append slice101_360448))).append (((slice101_376832.append slice101_393216).append (slice101_409600.append slice101_425984)).append ((slice101_442368.append slice101_458752).append (slice101_475136.append slice101_491520)))))

private theorem slice102_0 : BitSieve.Slice trialDivisors layout 102 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_16384 : BitSieve.Slice trialDivisors layout 102 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_32768 : BitSieve.Slice trialDivisors layout 102 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_49152 : BitSieve.Slice trialDivisors layout 102 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_65536 : BitSieve.Slice trialDivisors layout 102 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_81920 : BitSieve.Slice trialDivisors layout 102 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_98304 : BitSieve.Slice trialDivisors layout 102 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_114688 : BitSieve.Slice trialDivisors layout 102 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_131072 : BitSieve.Slice trialDivisors layout 102 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_147456 : BitSieve.Slice trialDivisors layout 102 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_163840 : BitSieve.Slice trialDivisors layout 102 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_180224 : BitSieve.Slice trialDivisors layout 102 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_196608 : BitSieve.Slice trialDivisors layout 102 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_212992 : BitSieve.Slice trialDivisors layout 102 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_229376 : BitSieve.Slice trialDivisors layout 102 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_245760 : BitSieve.Slice trialDivisors layout 102 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_262144 : BitSieve.Slice trialDivisors layout 102 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_278528 : BitSieve.Slice trialDivisors layout 102 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_294912 : BitSieve.Slice trialDivisors layout 102 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_311296 : BitSieve.Slice trialDivisors layout 102 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_327680 : BitSieve.Slice trialDivisors layout 102 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_344064 : BitSieve.Slice trialDivisors layout 102 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_360448 : BitSieve.Slice trialDivisors layout 102 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_376832 : BitSieve.Slice trialDivisors layout 102 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_393216 : BitSieve.Slice trialDivisors layout 102 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_409600 : BitSieve.Slice trialDivisors layout 102 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_425984 : BitSieve.Slice trialDivisors layout 102 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_442368 : BitSieve.Slice trialDivisors layout 102 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_458752 : BitSieve.Slice trialDivisors layout 102 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_475136 : BitSieve.Slice trialDivisors layout 102 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice102_491520 : BitSieve.Slice trialDivisors layout 102 491520 8053 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask102 : layout.CheckedRange 102 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 499573) (by decide +kernel) ((((slice102_0.append (slice102_16384.append slice102_32768)).append ((slice102_49152.append slice102_65536).append (slice102_81920.append slice102_98304))).append (((slice102_114688.append slice102_131072).append (slice102_147456.append slice102_163840)).append ((slice102_180224.append slice102_196608).append (slice102_212992.append slice102_229376)))).append ((((slice102_245760.append slice102_262144).append (slice102_278528.append slice102_294912)).append ((slice102_311296.append slice102_327680).append (slice102_344064.append slice102_360448))).append (((slice102_376832.append slice102_393216).append (slice102_409600.append slice102_425984)).append ((slice102_442368.append slice102_458752).append (slice102_475136.append slice102_491520)))))

private theorem slice103_0 : BitSieve.Slice trialDivisors layout 103 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_16384 : BitSieve.Slice trialDivisors layout 103 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_32768 : BitSieve.Slice trialDivisors layout 103 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_49152 : BitSieve.Slice trialDivisors layout 103 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_65536 : BitSieve.Slice trialDivisors layout 103 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_81920 : BitSieve.Slice trialDivisors layout 103 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_98304 : BitSieve.Slice trialDivisors layout 103 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_114688 : BitSieve.Slice trialDivisors layout 103 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_131072 : BitSieve.Slice trialDivisors layout 103 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_147456 : BitSieve.Slice trialDivisors layout 103 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_163840 : BitSieve.Slice trialDivisors layout 103 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_180224 : BitSieve.Slice trialDivisors layout 103 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_196608 : BitSieve.Slice trialDivisors layout 103 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_212992 : BitSieve.Slice trialDivisors layout 103 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_229376 : BitSieve.Slice trialDivisors layout 103 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_245760 : BitSieve.Slice trialDivisors layout 103 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_262144 : BitSieve.Slice trialDivisors layout 103 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_278528 : BitSieve.Slice trialDivisors layout 103 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_294912 : BitSieve.Slice trialDivisors layout 103 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_311296 : BitSieve.Slice trialDivisors layout 103 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_327680 : BitSieve.Slice trialDivisors layout 103 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_344064 : BitSieve.Slice trialDivisors layout 103 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_360448 : BitSieve.Slice trialDivisors layout 103 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_376832 : BitSieve.Slice trialDivisors layout 103 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_393216 : BitSieve.Slice trialDivisors layout 103 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_409600 : BitSieve.Slice trialDivisors layout 103 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_425984 : BitSieve.Slice trialDivisors layout 103 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_442368 : BitSieve.Slice trialDivisors layout 103 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_458752 : BitSieve.Slice trialDivisors layout 103 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_475136 : BitSieve.Slice trialDivisors layout 103 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice103_491520 : BitSieve.Slice trialDivisors layout 103 491520 8552 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask103 : layout.CheckedRange 103 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 500072) (by decide +kernel) ((((slice103_0.append (slice103_16384.append slice103_32768)).append ((slice103_49152.append slice103_65536).append (slice103_81920.append slice103_98304))).append (((slice103_114688.append slice103_131072).append (slice103_147456.append slice103_163840)).append ((slice103_180224.append slice103_196608).append (slice103_212992.append slice103_229376)))).append ((((slice103_245760.append slice103_262144).append (slice103_278528.append slice103_294912)).append ((slice103_311296.append slice103_327680).append (slice103_344064.append slice103_360448))).append (((slice103_376832.append slice103_393216).append (slice103_409600.append slice103_425984)).append ((slice103_442368.append slice103_458752).append (slice103_475136.append slice103_491520)))))

theorem windowRange96 : layout.CheckedRange 96 8 :=
  (((mask96.append mask97).append (mask98.append mask99)).append ((mask100.append mask101).append (mask102.append mask103)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart29
