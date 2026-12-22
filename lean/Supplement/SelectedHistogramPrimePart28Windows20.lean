module

public import Supplement.SelectedHistogramPrimePart28Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart28

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice160_0 : BitSieve.Slice trialDivisors layout 160 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_16384 : BitSieve.Slice trialDivisors layout 160 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_32768 : BitSieve.Slice trialDivisors layout 160 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_49152 : BitSieve.Slice trialDivisors layout 160 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_65536 : BitSieve.Slice trialDivisors layout 160 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_81920 : BitSieve.Slice trialDivisors layout 160 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_98304 : BitSieve.Slice trialDivisors layout 160 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_114688 : BitSieve.Slice trialDivisors layout 160 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_131072 : BitSieve.Slice trialDivisors layout 160 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_147456 : BitSieve.Slice trialDivisors layout 160 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_163840 : BitSieve.Slice trialDivisors layout 160 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_180224 : BitSieve.Slice trialDivisors layout 160 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_196608 : BitSieve.Slice trialDivisors layout 160 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_212992 : BitSieve.Slice trialDivisors layout 160 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_229376 : BitSieve.Slice trialDivisors layout 160 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_245760 : BitSieve.Slice trialDivisors layout 160 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_262144 : BitSieve.Slice trialDivisors layout 160 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_278528 : BitSieve.Slice trialDivisors layout 160 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_294912 : BitSieve.Slice trialDivisors layout 160 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_311296 : BitSieve.Slice trialDivisors layout 160 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_327680 : BitSieve.Slice trialDivisors layout 160 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_344064 : BitSieve.Slice trialDivisors layout 160 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_360448 : BitSieve.Slice trialDivisors layout 160 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_376832 : BitSieve.Slice trialDivisors layout 160 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_393216 : BitSieve.Slice trialDivisors layout 160 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_409600 : BitSieve.Slice trialDivisors layout 160 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_425984 : BitSieve.Slice trialDivisors layout 160 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice160_442368 : BitSieve.Slice trialDivisors layout 160 442368 2960 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask160 : layout.CheckedRange 160 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 445328) (by decide +kernel) ((((slice160_0.append (slice160_16384.append slice160_32768)).append ((slice160_49152.append slice160_65536).append (slice160_81920.append slice160_98304))).append ((slice160_114688.append (slice160_131072.append slice160_147456)).append ((slice160_163840.append slice160_180224).append (slice160_196608.append slice160_212992)))).append (((slice160_229376.append (slice160_245760.append slice160_262144)).append ((slice160_278528.append slice160_294912).append (slice160_311296.append slice160_327680))).append ((slice160_344064.append (slice160_360448.append slice160_376832)).append ((slice160_393216.append slice160_409600).append (slice160_425984.append slice160_442368)))))

private theorem slice161_0 : BitSieve.Slice trialDivisors layout 161 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_16384 : BitSieve.Slice trialDivisors layout 161 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_32768 : BitSieve.Slice trialDivisors layout 161 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_49152 : BitSieve.Slice trialDivisors layout 161 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_65536 : BitSieve.Slice trialDivisors layout 161 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_81920 : BitSieve.Slice trialDivisors layout 161 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_98304 : BitSieve.Slice trialDivisors layout 161 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_114688 : BitSieve.Slice trialDivisors layout 161 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_131072 : BitSieve.Slice trialDivisors layout 161 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_147456 : BitSieve.Slice trialDivisors layout 161 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_163840 : BitSieve.Slice trialDivisors layout 161 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_180224 : BitSieve.Slice trialDivisors layout 161 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_196608 : BitSieve.Slice trialDivisors layout 161 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_212992 : BitSieve.Slice trialDivisors layout 161 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_229376 : BitSieve.Slice trialDivisors layout 161 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_245760 : BitSieve.Slice trialDivisors layout 161 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_262144 : BitSieve.Slice trialDivisors layout 161 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_278528 : BitSieve.Slice trialDivisors layout 161 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_294912 : BitSieve.Slice trialDivisors layout 161 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_311296 : BitSieve.Slice trialDivisors layout 161 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_327680 : BitSieve.Slice trialDivisors layout 161 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_344064 : BitSieve.Slice trialDivisors layout 161 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_360448 : BitSieve.Slice trialDivisors layout 161 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_376832 : BitSieve.Slice trialDivisors layout 161 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_393216 : BitSieve.Slice trialDivisors layout 161 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_409600 : BitSieve.Slice trialDivisors layout 161 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_425984 : BitSieve.Slice trialDivisors layout 161 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice161_442368 : BitSieve.Slice trialDivisors layout 161 442368 3405 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask161 : layout.CheckedRange 161 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 445773) (by decide +kernel) ((((slice161_0.append (slice161_16384.append slice161_32768)).append ((slice161_49152.append slice161_65536).append (slice161_81920.append slice161_98304))).append ((slice161_114688.append (slice161_131072.append slice161_147456)).append ((slice161_163840.append slice161_180224).append (slice161_196608.append slice161_212992)))).append (((slice161_229376.append (slice161_245760.append slice161_262144)).append ((slice161_278528.append slice161_294912).append (slice161_311296.append slice161_327680))).append ((slice161_344064.append (slice161_360448.append slice161_376832)).append ((slice161_393216.append slice161_409600).append (slice161_425984.append slice161_442368)))))

private theorem slice162_0 : BitSieve.Slice trialDivisors layout 162 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_16384 : BitSieve.Slice trialDivisors layout 162 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_32768 : BitSieve.Slice trialDivisors layout 162 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_49152 : BitSieve.Slice trialDivisors layout 162 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_65536 : BitSieve.Slice trialDivisors layout 162 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_81920 : BitSieve.Slice trialDivisors layout 162 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_98304 : BitSieve.Slice trialDivisors layout 162 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_114688 : BitSieve.Slice trialDivisors layout 162 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_131072 : BitSieve.Slice trialDivisors layout 162 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_147456 : BitSieve.Slice trialDivisors layout 162 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_163840 : BitSieve.Slice trialDivisors layout 162 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_180224 : BitSieve.Slice trialDivisors layout 162 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_196608 : BitSieve.Slice trialDivisors layout 162 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_212992 : BitSieve.Slice trialDivisors layout 162 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_229376 : BitSieve.Slice trialDivisors layout 162 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_245760 : BitSieve.Slice trialDivisors layout 162 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_262144 : BitSieve.Slice trialDivisors layout 162 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_278528 : BitSieve.Slice trialDivisors layout 162 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_294912 : BitSieve.Slice trialDivisors layout 162 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_311296 : BitSieve.Slice trialDivisors layout 162 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_327680 : BitSieve.Slice trialDivisors layout 162 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_344064 : BitSieve.Slice trialDivisors layout 162 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_360448 : BitSieve.Slice trialDivisors layout 162 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_376832 : BitSieve.Slice trialDivisors layout 162 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_393216 : BitSieve.Slice trialDivisors layout 162 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_409600 : BitSieve.Slice trialDivisors layout 162 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_425984 : BitSieve.Slice trialDivisors layout 162 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice162_442368 : BitSieve.Slice trialDivisors layout 162 442368 3851 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask162 : layout.CheckedRange 162 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 446219) (by decide +kernel) ((((slice162_0.append (slice162_16384.append slice162_32768)).append ((slice162_49152.append slice162_65536).append (slice162_81920.append slice162_98304))).append ((slice162_114688.append (slice162_131072.append slice162_147456)).append ((slice162_163840.append slice162_180224).append (slice162_196608.append slice162_212992)))).append (((slice162_229376.append (slice162_245760.append slice162_262144)).append ((slice162_278528.append slice162_294912).append (slice162_311296.append slice162_327680))).append ((slice162_344064.append (slice162_360448.append slice162_376832)).append ((slice162_393216.append slice162_409600).append (slice162_425984.append slice162_442368)))))

private theorem slice163_0 : BitSieve.Slice trialDivisors layout 163 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_16384 : BitSieve.Slice trialDivisors layout 163 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_32768 : BitSieve.Slice trialDivisors layout 163 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_49152 : BitSieve.Slice trialDivisors layout 163 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_65536 : BitSieve.Slice trialDivisors layout 163 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_81920 : BitSieve.Slice trialDivisors layout 163 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_98304 : BitSieve.Slice trialDivisors layout 163 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_114688 : BitSieve.Slice trialDivisors layout 163 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_131072 : BitSieve.Slice trialDivisors layout 163 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_147456 : BitSieve.Slice trialDivisors layout 163 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_163840 : BitSieve.Slice trialDivisors layout 163 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_180224 : BitSieve.Slice trialDivisors layout 163 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_196608 : BitSieve.Slice trialDivisors layout 163 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_212992 : BitSieve.Slice trialDivisors layout 163 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_229376 : BitSieve.Slice trialDivisors layout 163 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_245760 : BitSieve.Slice trialDivisors layout 163 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_262144 : BitSieve.Slice trialDivisors layout 163 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_278528 : BitSieve.Slice trialDivisors layout 163 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_294912 : BitSieve.Slice trialDivisors layout 163 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_311296 : BitSieve.Slice trialDivisors layout 163 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_327680 : BitSieve.Slice trialDivisors layout 163 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_344064 : BitSieve.Slice trialDivisors layout 163 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_360448 : BitSieve.Slice trialDivisors layout 163 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_376832 : BitSieve.Slice trialDivisors layout 163 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_393216 : BitSieve.Slice trialDivisors layout 163 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_409600 : BitSieve.Slice trialDivisors layout 163 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_425984 : BitSieve.Slice trialDivisors layout 163 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice163_442368 : BitSieve.Slice trialDivisors layout 163 442368 4297 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask163 : layout.CheckedRange 163 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 446665) (by decide +kernel) ((((slice163_0.append (slice163_16384.append slice163_32768)).append ((slice163_49152.append slice163_65536).append (slice163_81920.append slice163_98304))).append ((slice163_114688.append (slice163_131072.append slice163_147456)).append ((slice163_163840.append slice163_180224).append (slice163_196608.append slice163_212992)))).append (((slice163_229376.append (slice163_245760.append slice163_262144)).append ((slice163_278528.append slice163_294912).append (slice163_311296.append slice163_327680))).append ((slice163_344064.append (slice163_360448.append slice163_376832)).append ((slice163_393216.append slice163_409600).append (slice163_425984.append slice163_442368)))))

private theorem slice164_0 : BitSieve.Slice trialDivisors layout 164 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_16384 : BitSieve.Slice trialDivisors layout 164 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_32768 : BitSieve.Slice trialDivisors layout 164 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_49152 : BitSieve.Slice trialDivisors layout 164 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_65536 : BitSieve.Slice trialDivisors layout 164 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_81920 : BitSieve.Slice trialDivisors layout 164 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_98304 : BitSieve.Slice trialDivisors layout 164 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_114688 : BitSieve.Slice trialDivisors layout 164 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_131072 : BitSieve.Slice trialDivisors layout 164 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_147456 : BitSieve.Slice trialDivisors layout 164 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_163840 : BitSieve.Slice trialDivisors layout 164 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_180224 : BitSieve.Slice trialDivisors layout 164 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_196608 : BitSieve.Slice trialDivisors layout 164 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_212992 : BitSieve.Slice trialDivisors layout 164 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_229376 : BitSieve.Slice trialDivisors layout 164 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_245760 : BitSieve.Slice trialDivisors layout 164 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_262144 : BitSieve.Slice trialDivisors layout 164 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_278528 : BitSieve.Slice trialDivisors layout 164 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_294912 : BitSieve.Slice trialDivisors layout 164 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_311296 : BitSieve.Slice trialDivisors layout 164 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_327680 : BitSieve.Slice trialDivisors layout 164 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_344064 : BitSieve.Slice trialDivisors layout 164 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_360448 : BitSieve.Slice trialDivisors layout 164 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_376832 : BitSieve.Slice trialDivisors layout 164 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_393216 : BitSieve.Slice trialDivisors layout 164 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_409600 : BitSieve.Slice trialDivisors layout 164 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_425984 : BitSieve.Slice trialDivisors layout 164 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice164_442368 : BitSieve.Slice trialDivisors layout 164 442368 4743 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask164 : layout.CheckedRange 164 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 447111) (by decide +kernel) ((((slice164_0.append (slice164_16384.append slice164_32768)).append ((slice164_49152.append slice164_65536).append (slice164_81920.append slice164_98304))).append ((slice164_114688.append (slice164_131072.append slice164_147456)).append ((slice164_163840.append slice164_180224).append (slice164_196608.append slice164_212992)))).append (((slice164_229376.append (slice164_245760.append slice164_262144)).append ((slice164_278528.append slice164_294912).append (slice164_311296.append slice164_327680))).append ((slice164_344064.append (slice164_360448.append slice164_376832)).append ((slice164_393216.append slice164_409600).append (slice164_425984.append slice164_442368)))))

private theorem slice165_0 : BitSieve.Slice trialDivisors layout 165 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_16384 : BitSieve.Slice trialDivisors layout 165 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_32768 : BitSieve.Slice trialDivisors layout 165 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_49152 : BitSieve.Slice trialDivisors layout 165 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_65536 : BitSieve.Slice trialDivisors layout 165 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_81920 : BitSieve.Slice trialDivisors layout 165 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_98304 : BitSieve.Slice trialDivisors layout 165 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_114688 : BitSieve.Slice trialDivisors layout 165 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_131072 : BitSieve.Slice trialDivisors layout 165 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_147456 : BitSieve.Slice trialDivisors layout 165 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_163840 : BitSieve.Slice trialDivisors layout 165 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_180224 : BitSieve.Slice trialDivisors layout 165 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_196608 : BitSieve.Slice trialDivisors layout 165 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_212992 : BitSieve.Slice trialDivisors layout 165 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_229376 : BitSieve.Slice trialDivisors layout 165 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_245760 : BitSieve.Slice trialDivisors layout 165 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_262144 : BitSieve.Slice trialDivisors layout 165 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_278528 : BitSieve.Slice trialDivisors layout 165 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_294912 : BitSieve.Slice trialDivisors layout 165 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_311296 : BitSieve.Slice trialDivisors layout 165 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_327680 : BitSieve.Slice trialDivisors layout 165 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_344064 : BitSieve.Slice trialDivisors layout 165 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_360448 : BitSieve.Slice trialDivisors layout 165 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_376832 : BitSieve.Slice trialDivisors layout 165 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_393216 : BitSieve.Slice trialDivisors layout 165 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_409600 : BitSieve.Slice trialDivisors layout 165 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_425984 : BitSieve.Slice trialDivisors layout 165 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice165_442368 : BitSieve.Slice trialDivisors layout 165 442368 5191 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask165 : layout.CheckedRange 165 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 447559) (by decide +kernel) ((((slice165_0.append (slice165_16384.append slice165_32768)).append ((slice165_49152.append slice165_65536).append (slice165_81920.append slice165_98304))).append ((slice165_114688.append (slice165_131072.append slice165_147456)).append ((slice165_163840.append slice165_180224).append (slice165_196608.append slice165_212992)))).append (((slice165_229376.append (slice165_245760.append slice165_262144)).append ((slice165_278528.append slice165_294912).append (slice165_311296.append slice165_327680))).append ((slice165_344064.append (slice165_360448.append slice165_376832)).append ((slice165_393216.append slice165_409600).append (slice165_425984.append slice165_442368)))))

private theorem slice166_0 : BitSieve.Slice trialDivisors layout 166 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_16384 : BitSieve.Slice trialDivisors layout 166 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_32768 : BitSieve.Slice trialDivisors layout 166 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_49152 : BitSieve.Slice trialDivisors layout 166 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_65536 : BitSieve.Slice trialDivisors layout 166 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_81920 : BitSieve.Slice trialDivisors layout 166 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_98304 : BitSieve.Slice trialDivisors layout 166 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_114688 : BitSieve.Slice trialDivisors layout 166 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_131072 : BitSieve.Slice trialDivisors layout 166 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_147456 : BitSieve.Slice trialDivisors layout 166 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_163840 : BitSieve.Slice trialDivisors layout 166 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_180224 : BitSieve.Slice trialDivisors layout 166 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_196608 : BitSieve.Slice trialDivisors layout 166 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_212992 : BitSieve.Slice trialDivisors layout 166 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_229376 : BitSieve.Slice trialDivisors layout 166 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_245760 : BitSieve.Slice trialDivisors layout 166 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_262144 : BitSieve.Slice trialDivisors layout 166 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_278528 : BitSieve.Slice trialDivisors layout 166 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_294912 : BitSieve.Slice trialDivisors layout 166 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_311296 : BitSieve.Slice trialDivisors layout 166 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_327680 : BitSieve.Slice trialDivisors layout 166 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_344064 : BitSieve.Slice trialDivisors layout 166 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_360448 : BitSieve.Slice trialDivisors layout 166 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_376832 : BitSieve.Slice trialDivisors layout 166 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_393216 : BitSieve.Slice trialDivisors layout 166 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_409600 : BitSieve.Slice trialDivisors layout 166 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_425984 : BitSieve.Slice trialDivisors layout 166 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice166_442368 : BitSieve.Slice trialDivisors layout 166 442368 5639 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask166 : layout.CheckedRange 166 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 448007) (by decide +kernel) ((((slice166_0.append (slice166_16384.append slice166_32768)).append ((slice166_49152.append slice166_65536).append (slice166_81920.append slice166_98304))).append ((slice166_114688.append (slice166_131072.append slice166_147456)).append ((slice166_163840.append slice166_180224).append (slice166_196608.append slice166_212992)))).append (((slice166_229376.append (slice166_245760.append slice166_262144)).append ((slice166_278528.append slice166_294912).append (slice166_311296.append slice166_327680))).append ((slice166_344064.append (slice166_360448.append slice166_376832)).append ((slice166_393216.append slice166_409600).append (slice166_425984.append slice166_442368)))))

private theorem slice167_0 : BitSieve.Slice trialDivisors layout 167 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_16384 : BitSieve.Slice trialDivisors layout 167 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_32768 : BitSieve.Slice trialDivisors layout 167 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_49152 : BitSieve.Slice trialDivisors layout 167 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_65536 : BitSieve.Slice trialDivisors layout 167 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_81920 : BitSieve.Slice trialDivisors layout 167 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_98304 : BitSieve.Slice trialDivisors layout 167 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_114688 : BitSieve.Slice trialDivisors layout 167 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_131072 : BitSieve.Slice trialDivisors layout 167 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_147456 : BitSieve.Slice trialDivisors layout 167 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_163840 : BitSieve.Slice trialDivisors layout 167 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_180224 : BitSieve.Slice trialDivisors layout 167 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_196608 : BitSieve.Slice trialDivisors layout 167 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_212992 : BitSieve.Slice trialDivisors layout 167 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_229376 : BitSieve.Slice trialDivisors layout 167 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_245760 : BitSieve.Slice trialDivisors layout 167 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_262144 : BitSieve.Slice trialDivisors layout 167 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_278528 : BitSieve.Slice trialDivisors layout 167 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_294912 : BitSieve.Slice trialDivisors layout 167 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_311296 : BitSieve.Slice trialDivisors layout 167 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_327680 : BitSieve.Slice trialDivisors layout 167 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_344064 : BitSieve.Slice trialDivisors layout 167 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_360448 : BitSieve.Slice trialDivisors layout 167 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_376832 : BitSieve.Slice trialDivisors layout 167 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_393216 : BitSieve.Slice trialDivisors layout 167 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_409600 : BitSieve.Slice trialDivisors layout 167 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_425984 : BitSieve.Slice trialDivisors layout 167 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice167_442368 : BitSieve.Slice trialDivisors layout 167 442368 6086 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask167 : layout.CheckedRange 167 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 448454) (by decide +kernel) ((((slice167_0.append (slice167_16384.append slice167_32768)).append ((slice167_49152.append slice167_65536).append (slice167_81920.append slice167_98304))).append ((slice167_114688.append (slice167_131072.append slice167_147456)).append ((slice167_163840.append slice167_180224).append (slice167_196608.append slice167_212992)))).append (((slice167_229376.append (slice167_245760.append slice167_262144)).append ((slice167_278528.append slice167_294912).append (slice167_311296.append slice167_327680))).append ((slice167_344064.append (slice167_360448.append slice167_376832)).append ((slice167_393216.append slice167_409600).append (slice167_425984.append slice167_442368)))))

theorem windowRange160 : layout.CheckedRange 160 8 :=
  (((mask160.append mask161).append (mask162.append mask163)).append ((mask164.append mask165).append (mask166.append mask167)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart28
