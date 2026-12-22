module

public import Supplement.SelectedHistogramPrimePart29Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart29

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice8_0 : BitSieve.Slice trialDivisors layout 8 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_16384 : BitSieve.Slice trialDivisors layout 8 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_32768 : BitSieve.Slice trialDivisors layout 8 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_49152 : BitSieve.Slice trialDivisors layout 8 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_65536 : BitSieve.Slice trialDivisors layout 8 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_81920 : BitSieve.Slice trialDivisors layout 8 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_98304 : BitSieve.Slice trialDivisors layout 8 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_114688 : BitSieve.Slice trialDivisors layout 8 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_131072 : BitSieve.Slice trialDivisors layout 8 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_147456 : BitSieve.Slice trialDivisors layout 8 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_163840 : BitSieve.Slice trialDivisors layout 8 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_180224 : BitSieve.Slice trialDivisors layout 8 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_196608 : BitSieve.Slice trialDivisors layout 8 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_212992 : BitSieve.Slice trialDivisors layout 8 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_229376 : BitSieve.Slice trialDivisors layout 8 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_245760 : BitSieve.Slice trialDivisors layout 8 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_262144 : BitSieve.Slice trialDivisors layout 8 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_278528 : BitSieve.Slice trialDivisors layout 8 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_294912 : BitSieve.Slice trialDivisors layout 8 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_311296 : BitSieve.Slice trialDivisors layout 8 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_327680 : BitSieve.Slice trialDivisors layout 8 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_344064 : BitSieve.Slice trialDivisors layout 8 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_360448 : BitSieve.Slice trialDivisors layout 8 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_376832 : BitSieve.Slice trialDivisors layout 8 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_393216 : BitSieve.Slice trialDivisors layout 8 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_409600 : BitSieve.Slice trialDivisors layout 8 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_425984 : BitSieve.Slice trialDivisors layout 8 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice8_442368 : BitSieve.Slice trialDivisors layout 8 442368 12405 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask8 : layout.CheckedRange 8 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 454773) (by decide +kernel) ((((slice8_0.append (slice8_16384.append slice8_32768)).append ((slice8_49152.append slice8_65536).append (slice8_81920.append slice8_98304))).append ((slice8_114688.append (slice8_131072.append slice8_147456)).append ((slice8_163840.append slice8_180224).append (slice8_196608.append slice8_212992)))).append (((slice8_229376.append (slice8_245760.append slice8_262144)).append ((slice8_278528.append slice8_294912).append (slice8_311296.append slice8_327680))).append ((slice8_344064.append (slice8_360448.append slice8_376832)).append ((slice8_393216.append slice8_409600).append (slice8_425984.append slice8_442368)))))

private theorem slice9_0 : BitSieve.Slice trialDivisors layout 9 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_16384 : BitSieve.Slice trialDivisors layout 9 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_32768 : BitSieve.Slice trialDivisors layout 9 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_49152 : BitSieve.Slice trialDivisors layout 9 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_65536 : BitSieve.Slice trialDivisors layout 9 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_81920 : BitSieve.Slice trialDivisors layout 9 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_98304 : BitSieve.Slice trialDivisors layout 9 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_114688 : BitSieve.Slice trialDivisors layout 9 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_131072 : BitSieve.Slice trialDivisors layout 9 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_147456 : BitSieve.Slice trialDivisors layout 9 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_163840 : BitSieve.Slice trialDivisors layout 9 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_180224 : BitSieve.Slice trialDivisors layout 9 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_196608 : BitSieve.Slice trialDivisors layout 9 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_212992 : BitSieve.Slice trialDivisors layout 9 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_229376 : BitSieve.Slice trialDivisors layout 9 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_245760 : BitSieve.Slice trialDivisors layout 9 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_262144 : BitSieve.Slice trialDivisors layout 9 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_278528 : BitSieve.Slice trialDivisors layout 9 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_294912 : BitSieve.Slice trialDivisors layout 9 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_311296 : BitSieve.Slice trialDivisors layout 9 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_327680 : BitSieve.Slice trialDivisors layout 9 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_344064 : BitSieve.Slice trialDivisors layout 9 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_360448 : BitSieve.Slice trialDivisors layout 9 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_376832 : BitSieve.Slice trialDivisors layout 9 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_393216 : BitSieve.Slice trialDivisors layout 9 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_409600 : BitSieve.Slice trialDivisors layout 9 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_425984 : BitSieve.Slice trialDivisors layout 9 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice9_442368 : BitSieve.Slice trialDivisors layout 9 442368 12861 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask9 : layout.CheckedRange 9 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 455229) (by decide +kernel) ((((slice9_0.append (slice9_16384.append slice9_32768)).append ((slice9_49152.append slice9_65536).append (slice9_81920.append slice9_98304))).append ((slice9_114688.append (slice9_131072.append slice9_147456)).append ((slice9_163840.append slice9_180224).append (slice9_196608.append slice9_212992)))).append (((slice9_229376.append (slice9_245760.append slice9_262144)).append ((slice9_278528.append slice9_294912).append (slice9_311296.append slice9_327680))).append ((slice9_344064.append (slice9_360448.append slice9_376832)).append ((slice9_393216.append slice9_409600).append (slice9_425984.append slice9_442368)))))

private theorem slice10_0 : BitSieve.Slice trialDivisors layout 10 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_16384 : BitSieve.Slice trialDivisors layout 10 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_32768 : BitSieve.Slice trialDivisors layout 10 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_49152 : BitSieve.Slice trialDivisors layout 10 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_65536 : BitSieve.Slice trialDivisors layout 10 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_81920 : BitSieve.Slice trialDivisors layout 10 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_98304 : BitSieve.Slice trialDivisors layout 10 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_114688 : BitSieve.Slice trialDivisors layout 10 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_131072 : BitSieve.Slice trialDivisors layout 10 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_147456 : BitSieve.Slice trialDivisors layout 10 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_163840 : BitSieve.Slice trialDivisors layout 10 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_180224 : BitSieve.Slice trialDivisors layout 10 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_196608 : BitSieve.Slice trialDivisors layout 10 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_212992 : BitSieve.Slice trialDivisors layout 10 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_229376 : BitSieve.Slice trialDivisors layout 10 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_245760 : BitSieve.Slice trialDivisors layout 10 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_262144 : BitSieve.Slice trialDivisors layout 10 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_278528 : BitSieve.Slice trialDivisors layout 10 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_294912 : BitSieve.Slice trialDivisors layout 10 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_311296 : BitSieve.Slice trialDivisors layout 10 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_327680 : BitSieve.Slice trialDivisors layout 10 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_344064 : BitSieve.Slice trialDivisors layout 10 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_360448 : BitSieve.Slice trialDivisors layout 10 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_376832 : BitSieve.Slice trialDivisors layout 10 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_393216 : BitSieve.Slice trialDivisors layout 10 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_409600 : BitSieve.Slice trialDivisors layout 10 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_425984 : BitSieve.Slice trialDivisors layout 10 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice10_442368 : BitSieve.Slice trialDivisors layout 10 442368 13315 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask10 : layout.CheckedRange 10 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 455683) (by decide +kernel) ((((slice10_0.append (slice10_16384.append slice10_32768)).append ((slice10_49152.append slice10_65536).append (slice10_81920.append slice10_98304))).append ((slice10_114688.append (slice10_131072.append slice10_147456)).append ((slice10_163840.append slice10_180224).append (slice10_196608.append slice10_212992)))).append (((slice10_229376.append (slice10_245760.append slice10_262144)).append ((slice10_278528.append slice10_294912).append (slice10_311296.append slice10_327680))).append ((slice10_344064.append (slice10_360448.append slice10_376832)).append ((slice10_393216.append slice10_409600).append (slice10_425984.append slice10_442368)))))

private theorem slice11_0 : BitSieve.Slice trialDivisors layout 11 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_16384 : BitSieve.Slice trialDivisors layout 11 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_32768 : BitSieve.Slice trialDivisors layout 11 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_49152 : BitSieve.Slice trialDivisors layout 11 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_65536 : BitSieve.Slice trialDivisors layout 11 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_81920 : BitSieve.Slice trialDivisors layout 11 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_98304 : BitSieve.Slice trialDivisors layout 11 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_114688 : BitSieve.Slice trialDivisors layout 11 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_131072 : BitSieve.Slice trialDivisors layout 11 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_147456 : BitSieve.Slice trialDivisors layout 11 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_163840 : BitSieve.Slice trialDivisors layout 11 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_180224 : BitSieve.Slice trialDivisors layout 11 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_196608 : BitSieve.Slice trialDivisors layout 11 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_212992 : BitSieve.Slice trialDivisors layout 11 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_229376 : BitSieve.Slice trialDivisors layout 11 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_245760 : BitSieve.Slice trialDivisors layout 11 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_262144 : BitSieve.Slice trialDivisors layout 11 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_278528 : BitSieve.Slice trialDivisors layout 11 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_294912 : BitSieve.Slice trialDivisors layout 11 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_311296 : BitSieve.Slice trialDivisors layout 11 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_327680 : BitSieve.Slice trialDivisors layout 11 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_344064 : BitSieve.Slice trialDivisors layout 11 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_360448 : BitSieve.Slice trialDivisors layout 11 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_376832 : BitSieve.Slice trialDivisors layout 11 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_393216 : BitSieve.Slice trialDivisors layout 11 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_409600 : BitSieve.Slice trialDivisors layout 11 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_425984 : BitSieve.Slice trialDivisors layout 11 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice11_442368 : BitSieve.Slice trialDivisors layout 11 442368 13772 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask11 : layout.CheckedRange 11 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 456140) (by decide +kernel) ((((slice11_0.append (slice11_16384.append slice11_32768)).append ((slice11_49152.append slice11_65536).append (slice11_81920.append slice11_98304))).append ((slice11_114688.append (slice11_131072.append slice11_147456)).append ((slice11_163840.append slice11_180224).append (slice11_196608.append slice11_212992)))).append (((slice11_229376.append (slice11_245760.append slice11_262144)).append ((slice11_278528.append slice11_294912).append (slice11_311296.append slice11_327680))).append ((slice11_344064.append (slice11_360448.append slice11_376832)).append ((slice11_393216.append slice11_409600).append (slice11_425984.append slice11_442368)))))

private theorem slice12_0 : BitSieve.Slice trialDivisors layout 12 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_16384 : BitSieve.Slice trialDivisors layout 12 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_32768 : BitSieve.Slice trialDivisors layout 12 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_49152 : BitSieve.Slice trialDivisors layout 12 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_65536 : BitSieve.Slice trialDivisors layout 12 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_81920 : BitSieve.Slice trialDivisors layout 12 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_98304 : BitSieve.Slice trialDivisors layout 12 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_114688 : BitSieve.Slice trialDivisors layout 12 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_131072 : BitSieve.Slice trialDivisors layout 12 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_147456 : BitSieve.Slice trialDivisors layout 12 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_163840 : BitSieve.Slice trialDivisors layout 12 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_180224 : BitSieve.Slice trialDivisors layout 12 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_196608 : BitSieve.Slice trialDivisors layout 12 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_212992 : BitSieve.Slice trialDivisors layout 12 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_229376 : BitSieve.Slice trialDivisors layout 12 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_245760 : BitSieve.Slice trialDivisors layout 12 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_262144 : BitSieve.Slice trialDivisors layout 12 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_278528 : BitSieve.Slice trialDivisors layout 12 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_294912 : BitSieve.Slice trialDivisors layout 12 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_311296 : BitSieve.Slice trialDivisors layout 12 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_327680 : BitSieve.Slice trialDivisors layout 12 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_344064 : BitSieve.Slice trialDivisors layout 12 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_360448 : BitSieve.Slice trialDivisors layout 12 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_376832 : BitSieve.Slice trialDivisors layout 12 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_393216 : BitSieve.Slice trialDivisors layout 12 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_409600 : BitSieve.Slice trialDivisors layout 12 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_425984 : BitSieve.Slice trialDivisors layout 12 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice12_442368 : BitSieve.Slice trialDivisors layout 12 442368 14227 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask12 : layout.CheckedRange 12 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 456595) (by decide +kernel) ((((slice12_0.append (slice12_16384.append slice12_32768)).append ((slice12_49152.append slice12_65536).append (slice12_81920.append slice12_98304))).append ((slice12_114688.append (slice12_131072.append slice12_147456)).append ((slice12_163840.append slice12_180224).append (slice12_196608.append slice12_212992)))).append (((slice12_229376.append (slice12_245760.append slice12_262144)).append ((slice12_278528.append slice12_294912).append (slice12_311296.append slice12_327680))).append ((slice12_344064.append (slice12_360448.append slice12_376832)).append ((slice12_393216.append slice12_409600).append (slice12_425984.append slice12_442368)))))

private theorem slice13_0 : BitSieve.Slice trialDivisors layout 13 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_16384 : BitSieve.Slice trialDivisors layout 13 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_32768 : BitSieve.Slice trialDivisors layout 13 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_49152 : BitSieve.Slice trialDivisors layout 13 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_65536 : BitSieve.Slice trialDivisors layout 13 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_81920 : BitSieve.Slice trialDivisors layout 13 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_98304 : BitSieve.Slice trialDivisors layout 13 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_114688 : BitSieve.Slice trialDivisors layout 13 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_131072 : BitSieve.Slice trialDivisors layout 13 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_147456 : BitSieve.Slice trialDivisors layout 13 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_163840 : BitSieve.Slice trialDivisors layout 13 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_180224 : BitSieve.Slice trialDivisors layout 13 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_196608 : BitSieve.Slice trialDivisors layout 13 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_212992 : BitSieve.Slice trialDivisors layout 13 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_229376 : BitSieve.Slice trialDivisors layout 13 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_245760 : BitSieve.Slice trialDivisors layout 13 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_262144 : BitSieve.Slice trialDivisors layout 13 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_278528 : BitSieve.Slice trialDivisors layout 13 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_294912 : BitSieve.Slice trialDivisors layout 13 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_311296 : BitSieve.Slice trialDivisors layout 13 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_327680 : BitSieve.Slice trialDivisors layout 13 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_344064 : BitSieve.Slice trialDivisors layout 13 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_360448 : BitSieve.Slice trialDivisors layout 13 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_376832 : BitSieve.Slice trialDivisors layout 13 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_393216 : BitSieve.Slice trialDivisors layout 13 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_409600 : BitSieve.Slice trialDivisors layout 13 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_425984 : BitSieve.Slice trialDivisors layout 13 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice13_442368 : BitSieve.Slice trialDivisors layout 13 442368 14684 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask13 : layout.CheckedRange 13 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 457052) (by decide +kernel) ((((slice13_0.append (slice13_16384.append slice13_32768)).append ((slice13_49152.append slice13_65536).append (slice13_81920.append slice13_98304))).append ((slice13_114688.append (slice13_131072.append slice13_147456)).append ((slice13_163840.append slice13_180224).append (slice13_196608.append slice13_212992)))).append (((slice13_229376.append (slice13_245760.append slice13_262144)).append ((slice13_278528.append slice13_294912).append (slice13_311296.append slice13_327680))).append ((slice13_344064.append (slice13_360448.append slice13_376832)).append ((slice13_393216.append slice13_409600).append (slice13_425984.append slice13_442368)))))

private theorem slice14_0 : BitSieve.Slice trialDivisors layout 14 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_16384 : BitSieve.Slice trialDivisors layout 14 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_32768 : BitSieve.Slice trialDivisors layout 14 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_49152 : BitSieve.Slice trialDivisors layout 14 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_65536 : BitSieve.Slice trialDivisors layout 14 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_81920 : BitSieve.Slice trialDivisors layout 14 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_98304 : BitSieve.Slice trialDivisors layout 14 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_114688 : BitSieve.Slice trialDivisors layout 14 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_131072 : BitSieve.Slice trialDivisors layout 14 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_147456 : BitSieve.Slice trialDivisors layout 14 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_163840 : BitSieve.Slice trialDivisors layout 14 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_180224 : BitSieve.Slice trialDivisors layout 14 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_196608 : BitSieve.Slice trialDivisors layout 14 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_212992 : BitSieve.Slice trialDivisors layout 14 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_229376 : BitSieve.Slice trialDivisors layout 14 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_245760 : BitSieve.Slice trialDivisors layout 14 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_262144 : BitSieve.Slice trialDivisors layout 14 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_278528 : BitSieve.Slice trialDivisors layout 14 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_294912 : BitSieve.Slice trialDivisors layout 14 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_311296 : BitSieve.Slice trialDivisors layout 14 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_327680 : BitSieve.Slice trialDivisors layout 14 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_344064 : BitSieve.Slice trialDivisors layout 14 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_360448 : BitSieve.Slice trialDivisors layout 14 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_376832 : BitSieve.Slice trialDivisors layout 14 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_393216 : BitSieve.Slice trialDivisors layout 14 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_409600 : BitSieve.Slice trialDivisors layout 14 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_425984 : BitSieve.Slice trialDivisors layout 14 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice14_442368 : BitSieve.Slice trialDivisors layout 14 442368 15141 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask14 : layout.CheckedRange 14 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 457509) (by decide +kernel) ((((slice14_0.append (slice14_16384.append slice14_32768)).append ((slice14_49152.append slice14_65536).append (slice14_81920.append slice14_98304))).append ((slice14_114688.append (slice14_131072.append slice14_147456)).append ((slice14_163840.append slice14_180224).append (slice14_196608.append slice14_212992)))).append (((slice14_229376.append (slice14_245760.append slice14_262144)).append ((slice14_278528.append slice14_294912).append (slice14_311296.append slice14_327680))).append ((slice14_344064.append (slice14_360448.append slice14_376832)).append ((slice14_393216.append slice14_409600).append (slice14_425984.append slice14_442368)))))

private theorem slice15_0 : BitSieve.Slice trialDivisors layout 15 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_16384 : BitSieve.Slice trialDivisors layout 15 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_32768 : BitSieve.Slice trialDivisors layout 15 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_49152 : BitSieve.Slice trialDivisors layout 15 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_65536 : BitSieve.Slice trialDivisors layout 15 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_81920 : BitSieve.Slice trialDivisors layout 15 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_98304 : BitSieve.Slice trialDivisors layout 15 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_114688 : BitSieve.Slice trialDivisors layout 15 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_131072 : BitSieve.Slice trialDivisors layout 15 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_147456 : BitSieve.Slice trialDivisors layout 15 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_163840 : BitSieve.Slice trialDivisors layout 15 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_180224 : BitSieve.Slice trialDivisors layout 15 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_196608 : BitSieve.Slice trialDivisors layout 15 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_212992 : BitSieve.Slice trialDivisors layout 15 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_229376 : BitSieve.Slice trialDivisors layout 15 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_245760 : BitSieve.Slice trialDivisors layout 15 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_262144 : BitSieve.Slice trialDivisors layout 15 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_278528 : BitSieve.Slice trialDivisors layout 15 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_294912 : BitSieve.Slice trialDivisors layout 15 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_311296 : BitSieve.Slice trialDivisors layout 15 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_327680 : BitSieve.Slice trialDivisors layout 15 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_344064 : BitSieve.Slice trialDivisors layout 15 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_360448 : BitSieve.Slice trialDivisors layout 15 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_376832 : BitSieve.Slice trialDivisors layout 15 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_393216 : BitSieve.Slice trialDivisors layout 15 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_409600 : BitSieve.Slice trialDivisors layout 15 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_425984 : BitSieve.Slice trialDivisors layout 15 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice15_442368 : BitSieve.Slice trialDivisors layout 15 442368 15599 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask15 : layout.CheckedRange 15 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 457967) (by decide +kernel) ((((slice15_0.append (slice15_16384.append slice15_32768)).append ((slice15_49152.append slice15_65536).append (slice15_81920.append slice15_98304))).append ((slice15_114688.append (slice15_131072.append slice15_147456)).append ((slice15_163840.append slice15_180224).append (slice15_196608.append slice15_212992)))).append (((slice15_229376.append (slice15_245760.append slice15_262144)).append ((slice15_278528.append slice15_294912).append (slice15_311296.append slice15_327680))).append ((slice15_344064.append (slice15_360448.append slice15_376832)).append ((slice15_393216.append slice15_409600).append (slice15_425984.append slice15_442368)))))

theorem windowRange8 : layout.CheckedRange 8 8 :=
  (((mask8.append mask9).append (mask10.append mask11)).append ((mask12.append mask13).append (mask14.append mask15)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart29
