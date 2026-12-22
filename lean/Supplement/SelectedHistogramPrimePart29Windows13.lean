module

public import Supplement.SelectedHistogramPrimePart29Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart29

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice104_0 : BitSieve.Slice trialDivisors layout 104 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_16384 : BitSieve.Slice trialDivisors layout 104 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_32768 : BitSieve.Slice trialDivisors layout 104 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_49152 : BitSieve.Slice trialDivisors layout 104 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_65536 : BitSieve.Slice trialDivisors layout 104 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_81920 : BitSieve.Slice trialDivisors layout 104 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_98304 : BitSieve.Slice trialDivisors layout 104 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_114688 : BitSieve.Slice trialDivisors layout 104 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_131072 : BitSieve.Slice trialDivisors layout 104 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_147456 : BitSieve.Slice trialDivisors layout 104 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_163840 : BitSieve.Slice trialDivisors layout 104 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_180224 : BitSieve.Slice trialDivisors layout 104 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_196608 : BitSieve.Slice trialDivisors layout 104 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_212992 : BitSieve.Slice trialDivisors layout 104 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_229376 : BitSieve.Slice trialDivisors layout 104 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_245760 : BitSieve.Slice trialDivisors layout 104 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_262144 : BitSieve.Slice trialDivisors layout 104 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_278528 : BitSieve.Slice trialDivisors layout 104 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_294912 : BitSieve.Slice trialDivisors layout 104 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_311296 : BitSieve.Slice trialDivisors layout 104 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_327680 : BitSieve.Slice trialDivisors layout 104 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_344064 : BitSieve.Slice trialDivisors layout 104 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_360448 : BitSieve.Slice trialDivisors layout 104 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_376832 : BitSieve.Slice trialDivisors layout 104 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_393216 : BitSieve.Slice trialDivisors layout 104 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_409600 : BitSieve.Slice trialDivisors layout 104 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_425984 : BitSieve.Slice trialDivisors layout 104 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_442368 : BitSieve.Slice trialDivisors layout 104 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_458752 : BitSieve.Slice trialDivisors layout 104 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_475136 : BitSieve.Slice trialDivisors layout 104 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice104_491520 : BitSieve.Slice trialDivisors layout 104 491520 9052 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask104 : layout.CheckedRange 104 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 500572) (by decide +kernel) ((((slice104_0.append (slice104_16384.append slice104_32768)).append ((slice104_49152.append slice104_65536).append (slice104_81920.append slice104_98304))).append (((slice104_114688.append slice104_131072).append (slice104_147456.append slice104_163840)).append ((slice104_180224.append slice104_196608).append (slice104_212992.append slice104_229376)))).append ((((slice104_245760.append slice104_262144).append (slice104_278528.append slice104_294912)).append ((slice104_311296.append slice104_327680).append (slice104_344064.append slice104_360448))).append (((slice104_376832.append slice104_393216).append (slice104_409600.append slice104_425984)).append ((slice104_442368.append slice104_458752).append (slice104_475136.append slice104_491520)))))

private theorem slice105_0 : BitSieve.Slice trialDivisors layout 105 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_16384 : BitSieve.Slice trialDivisors layout 105 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_32768 : BitSieve.Slice trialDivisors layout 105 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_49152 : BitSieve.Slice trialDivisors layout 105 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_65536 : BitSieve.Slice trialDivisors layout 105 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_81920 : BitSieve.Slice trialDivisors layout 105 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_98304 : BitSieve.Slice trialDivisors layout 105 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_114688 : BitSieve.Slice trialDivisors layout 105 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_131072 : BitSieve.Slice trialDivisors layout 105 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_147456 : BitSieve.Slice trialDivisors layout 105 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_163840 : BitSieve.Slice trialDivisors layout 105 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_180224 : BitSieve.Slice trialDivisors layout 105 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_196608 : BitSieve.Slice trialDivisors layout 105 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_212992 : BitSieve.Slice trialDivisors layout 105 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_229376 : BitSieve.Slice trialDivisors layout 105 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_245760 : BitSieve.Slice trialDivisors layout 105 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_262144 : BitSieve.Slice trialDivisors layout 105 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_278528 : BitSieve.Slice trialDivisors layout 105 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_294912 : BitSieve.Slice trialDivisors layout 105 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_311296 : BitSieve.Slice trialDivisors layout 105 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_327680 : BitSieve.Slice trialDivisors layout 105 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_344064 : BitSieve.Slice trialDivisors layout 105 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_360448 : BitSieve.Slice trialDivisors layout 105 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_376832 : BitSieve.Slice trialDivisors layout 105 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_393216 : BitSieve.Slice trialDivisors layout 105 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_409600 : BitSieve.Slice trialDivisors layout 105 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_425984 : BitSieve.Slice trialDivisors layout 105 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_442368 : BitSieve.Slice trialDivisors layout 105 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_458752 : BitSieve.Slice trialDivisors layout 105 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_475136 : BitSieve.Slice trialDivisors layout 105 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice105_491520 : BitSieve.Slice trialDivisors layout 105 491520 9553 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask105 : layout.CheckedRange 105 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 501073) (by decide +kernel) ((((slice105_0.append (slice105_16384.append slice105_32768)).append ((slice105_49152.append slice105_65536).append (slice105_81920.append slice105_98304))).append (((slice105_114688.append slice105_131072).append (slice105_147456.append slice105_163840)).append ((slice105_180224.append slice105_196608).append (slice105_212992.append slice105_229376)))).append ((((slice105_245760.append slice105_262144).append (slice105_278528.append slice105_294912)).append ((slice105_311296.append slice105_327680).append (slice105_344064.append slice105_360448))).append (((slice105_376832.append slice105_393216).append (slice105_409600.append slice105_425984)).append ((slice105_442368.append slice105_458752).append (slice105_475136.append slice105_491520)))))

private theorem slice106_0 : BitSieve.Slice trialDivisors layout 106 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_16384 : BitSieve.Slice trialDivisors layout 106 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_32768 : BitSieve.Slice trialDivisors layout 106 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_49152 : BitSieve.Slice trialDivisors layout 106 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_65536 : BitSieve.Slice trialDivisors layout 106 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_81920 : BitSieve.Slice trialDivisors layout 106 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_98304 : BitSieve.Slice trialDivisors layout 106 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_114688 : BitSieve.Slice trialDivisors layout 106 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_131072 : BitSieve.Slice trialDivisors layout 106 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_147456 : BitSieve.Slice trialDivisors layout 106 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_163840 : BitSieve.Slice trialDivisors layout 106 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_180224 : BitSieve.Slice trialDivisors layout 106 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_196608 : BitSieve.Slice trialDivisors layout 106 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_212992 : BitSieve.Slice trialDivisors layout 106 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_229376 : BitSieve.Slice trialDivisors layout 106 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_245760 : BitSieve.Slice trialDivisors layout 106 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_262144 : BitSieve.Slice trialDivisors layout 106 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_278528 : BitSieve.Slice trialDivisors layout 106 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_294912 : BitSieve.Slice trialDivisors layout 106 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_311296 : BitSieve.Slice trialDivisors layout 106 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_327680 : BitSieve.Slice trialDivisors layout 106 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_344064 : BitSieve.Slice trialDivisors layout 106 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_360448 : BitSieve.Slice trialDivisors layout 106 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_376832 : BitSieve.Slice trialDivisors layout 106 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_393216 : BitSieve.Slice trialDivisors layout 106 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_409600 : BitSieve.Slice trialDivisors layout 106 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_425984 : BitSieve.Slice trialDivisors layout 106 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_442368 : BitSieve.Slice trialDivisors layout 106 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_458752 : BitSieve.Slice trialDivisors layout 106 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_475136 : BitSieve.Slice trialDivisors layout 106 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice106_491520 : BitSieve.Slice trialDivisors layout 106 491520 10054 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask106 : layout.CheckedRange 106 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 501574) (by decide +kernel) ((((slice106_0.append (slice106_16384.append slice106_32768)).append ((slice106_49152.append slice106_65536).append (slice106_81920.append slice106_98304))).append (((slice106_114688.append slice106_131072).append (slice106_147456.append slice106_163840)).append ((slice106_180224.append slice106_196608).append (slice106_212992.append slice106_229376)))).append ((((slice106_245760.append slice106_262144).append (slice106_278528.append slice106_294912)).append ((slice106_311296.append slice106_327680).append (slice106_344064.append slice106_360448))).append (((slice106_376832.append slice106_393216).append (slice106_409600.append slice106_425984)).append ((slice106_442368.append slice106_458752).append (slice106_475136.append slice106_491520)))))

private theorem slice107_0 : BitSieve.Slice trialDivisors layout 107 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_16384 : BitSieve.Slice trialDivisors layout 107 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_32768 : BitSieve.Slice trialDivisors layout 107 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_49152 : BitSieve.Slice trialDivisors layout 107 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_65536 : BitSieve.Slice trialDivisors layout 107 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_81920 : BitSieve.Slice trialDivisors layout 107 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_98304 : BitSieve.Slice trialDivisors layout 107 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_114688 : BitSieve.Slice trialDivisors layout 107 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_131072 : BitSieve.Slice trialDivisors layout 107 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_147456 : BitSieve.Slice trialDivisors layout 107 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_163840 : BitSieve.Slice trialDivisors layout 107 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_180224 : BitSieve.Slice trialDivisors layout 107 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_196608 : BitSieve.Slice trialDivisors layout 107 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_212992 : BitSieve.Slice trialDivisors layout 107 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_229376 : BitSieve.Slice trialDivisors layout 107 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_245760 : BitSieve.Slice trialDivisors layout 107 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_262144 : BitSieve.Slice trialDivisors layout 107 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_278528 : BitSieve.Slice trialDivisors layout 107 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_294912 : BitSieve.Slice trialDivisors layout 107 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_311296 : BitSieve.Slice trialDivisors layout 107 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_327680 : BitSieve.Slice trialDivisors layout 107 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_344064 : BitSieve.Slice trialDivisors layout 107 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_360448 : BitSieve.Slice trialDivisors layout 107 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_376832 : BitSieve.Slice trialDivisors layout 107 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_393216 : BitSieve.Slice trialDivisors layout 107 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_409600 : BitSieve.Slice trialDivisors layout 107 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_425984 : BitSieve.Slice trialDivisors layout 107 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_442368 : BitSieve.Slice trialDivisors layout 107 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_458752 : BitSieve.Slice trialDivisors layout 107 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_475136 : BitSieve.Slice trialDivisors layout 107 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice107_491520 : BitSieve.Slice trialDivisors layout 107 491520 10556 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask107 : layout.CheckedRange 107 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 502076) (by decide +kernel) ((((slice107_0.append (slice107_16384.append slice107_32768)).append ((slice107_49152.append slice107_65536).append (slice107_81920.append slice107_98304))).append (((slice107_114688.append slice107_131072).append (slice107_147456.append slice107_163840)).append ((slice107_180224.append slice107_196608).append (slice107_212992.append slice107_229376)))).append ((((slice107_245760.append slice107_262144).append (slice107_278528.append slice107_294912)).append ((slice107_311296.append slice107_327680).append (slice107_344064.append slice107_360448))).append (((slice107_376832.append slice107_393216).append (slice107_409600.append slice107_425984)).append ((slice107_442368.append slice107_458752).append (slice107_475136.append slice107_491520)))))

private theorem slice108_0 : BitSieve.Slice trialDivisors layout 108 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_16384 : BitSieve.Slice trialDivisors layout 108 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_32768 : BitSieve.Slice trialDivisors layout 108 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_49152 : BitSieve.Slice trialDivisors layout 108 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_65536 : BitSieve.Slice trialDivisors layout 108 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_81920 : BitSieve.Slice trialDivisors layout 108 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_98304 : BitSieve.Slice trialDivisors layout 108 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_114688 : BitSieve.Slice trialDivisors layout 108 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_131072 : BitSieve.Slice trialDivisors layout 108 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_147456 : BitSieve.Slice trialDivisors layout 108 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_163840 : BitSieve.Slice trialDivisors layout 108 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_180224 : BitSieve.Slice trialDivisors layout 108 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_196608 : BitSieve.Slice trialDivisors layout 108 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_212992 : BitSieve.Slice trialDivisors layout 108 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_229376 : BitSieve.Slice trialDivisors layout 108 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_245760 : BitSieve.Slice trialDivisors layout 108 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_262144 : BitSieve.Slice trialDivisors layout 108 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_278528 : BitSieve.Slice trialDivisors layout 108 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_294912 : BitSieve.Slice trialDivisors layout 108 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_311296 : BitSieve.Slice trialDivisors layout 108 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_327680 : BitSieve.Slice trialDivisors layout 108 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_344064 : BitSieve.Slice trialDivisors layout 108 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_360448 : BitSieve.Slice trialDivisors layout 108 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_376832 : BitSieve.Slice trialDivisors layout 108 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_393216 : BitSieve.Slice trialDivisors layout 108 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_409600 : BitSieve.Slice trialDivisors layout 108 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_425984 : BitSieve.Slice trialDivisors layout 108 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_442368 : BitSieve.Slice trialDivisors layout 108 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_458752 : BitSieve.Slice trialDivisors layout 108 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_475136 : BitSieve.Slice trialDivisors layout 108 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice108_491520 : BitSieve.Slice trialDivisors layout 108 491520 11057 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask108 : layout.CheckedRange 108 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 502577) (by decide +kernel) ((((slice108_0.append (slice108_16384.append slice108_32768)).append ((slice108_49152.append slice108_65536).append (slice108_81920.append slice108_98304))).append (((slice108_114688.append slice108_131072).append (slice108_147456.append slice108_163840)).append ((slice108_180224.append slice108_196608).append (slice108_212992.append slice108_229376)))).append ((((slice108_245760.append slice108_262144).append (slice108_278528.append slice108_294912)).append ((slice108_311296.append slice108_327680).append (slice108_344064.append slice108_360448))).append (((slice108_376832.append slice108_393216).append (slice108_409600.append slice108_425984)).append ((slice108_442368.append slice108_458752).append (slice108_475136.append slice108_491520)))))

private theorem slice109_0 : BitSieve.Slice trialDivisors layout 109 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_16384 : BitSieve.Slice trialDivisors layout 109 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_32768 : BitSieve.Slice trialDivisors layout 109 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_49152 : BitSieve.Slice trialDivisors layout 109 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_65536 : BitSieve.Slice trialDivisors layout 109 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_81920 : BitSieve.Slice trialDivisors layout 109 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_98304 : BitSieve.Slice trialDivisors layout 109 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_114688 : BitSieve.Slice trialDivisors layout 109 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_131072 : BitSieve.Slice trialDivisors layout 109 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_147456 : BitSieve.Slice trialDivisors layout 109 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_163840 : BitSieve.Slice trialDivisors layout 109 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_180224 : BitSieve.Slice trialDivisors layout 109 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_196608 : BitSieve.Slice trialDivisors layout 109 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_212992 : BitSieve.Slice trialDivisors layout 109 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_229376 : BitSieve.Slice trialDivisors layout 109 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_245760 : BitSieve.Slice trialDivisors layout 109 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_262144 : BitSieve.Slice trialDivisors layout 109 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_278528 : BitSieve.Slice trialDivisors layout 109 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_294912 : BitSieve.Slice trialDivisors layout 109 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_311296 : BitSieve.Slice trialDivisors layout 109 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_327680 : BitSieve.Slice trialDivisors layout 109 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_344064 : BitSieve.Slice trialDivisors layout 109 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_360448 : BitSieve.Slice trialDivisors layout 109 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_376832 : BitSieve.Slice trialDivisors layout 109 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_393216 : BitSieve.Slice trialDivisors layout 109 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_409600 : BitSieve.Slice trialDivisors layout 109 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_425984 : BitSieve.Slice trialDivisors layout 109 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_442368 : BitSieve.Slice trialDivisors layout 109 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_458752 : BitSieve.Slice trialDivisors layout 109 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_475136 : BitSieve.Slice trialDivisors layout 109 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice109_491520 : BitSieve.Slice trialDivisors layout 109 491520 11560 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask109 : layout.CheckedRange 109 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 503080) (by decide +kernel) ((((slice109_0.append (slice109_16384.append slice109_32768)).append ((slice109_49152.append slice109_65536).append (slice109_81920.append slice109_98304))).append (((slice109_114688.append slice109_131072).append (slice109_147456.append slice109_163840)).append ((slice109_180224.append slice109_196608).append (slice109_212992.append slice109_229376)))).append ((((slice109_245760.append slice109_262144).append (slice109_278528.append slice109_294912)).append ((slice109_311296.append slice109_327680).append (slice109_344064.append slice109_360448))).append (((slice109_376832.append slice109_393216).append (slice109_409600.append slice109_425984)).append ((slice109_442368.append slice109_458752).append (slice109_475136.append slice109_491520)))))

private theorem slice110_0 : BitSieve.Slice trialDivisors layout 110 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_16384 : BitSieve.Slice trialDivisors layout 110 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_32768 : BitSieve.Slice trialDivisors layout 110 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_49152 : BitSieve.Slice trialDivisors layout 110 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_65536 : BitSieve.Slice trialDivisors layout 110 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_81920 : BitSieve.Slice trialDivisors layout 110 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_98304 : BitSieve.Slice trialDivisors layout 110 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_114688 : BitSieve.Slice trialDivisors layout 110 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_131072 : BitSieve.Slice trialDivisors layout 110 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_147456 : BitSieve.Slice trialDivisors layout 110 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_163840 : BitSieve.Slice trialDivisors layout 110 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_180224 : BitSieve.Slice trialDivisors layout 110 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_196608 : BitSieve.Slice trialDivisors layout 110 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_212992 : BitSieve.Slice trialDivisors layout 110 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_229376 : BitSieve.Slice trialDivisors layout 110 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_245760 : BitSieve.Slice trialDivisors layout 110 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_262144 : BitSieve.Slice trialDivisors layout 110 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_278528 : BitSieve.Slice trialDivisors layout 110 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_294912 : BitSieve.Slice trialDivisors layout 110 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_311296 : BitSieve.Slice trialDivisors layout 110 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_327680 : BitSieve.Slice trialDivisors layout 110 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_344064 : BitSieve.Slice trialDivisors layout 110 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_360448 : BitSieve.Slice trialDivisors layout 110 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_376832 : BitSieve.Slice trialDivisors layout 110 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_393216 : BitSieve.Slice trialDivisors layout 110 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_409600 : BitSieve.Slice trialDivisors layout 110 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_425984 : BitSieve.Slice trialDivisors layout 110 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_442368 : BitSieve.Slice trialDivisors layout 110 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_458752 : BitSieve.Slice trialDivisors layout 110 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_475136 : BitSieve.Slice trialDivisors layout 110 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice110_491520 : BitSieve.Slice trialDivisors layout 110 491520 12063 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask110 : layout.CheckedRange 110 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 503583) (by decide +kernel) ((((slice110_0.append (slice110_16384.append slice110_32768)).append ((slice110_49152.append slice110_65536).append (slice110_81920.append slice110_98304))).append (((slice110_114688.append slice110_131072).append (slice110_147456.append slice110_163840)).append ((slice110_180224.append slice110_196608).append (slice110_212992.append slice110_229376)))).append ((((slice110_245760.append slice110_262144).append (slice110_278528.append slice110_294912)).append ((slice110_311296.append slice110_327680).append (slice110_344064.append slice110_360448))).append (((slice110_376832.append slice110_393216).append (slice110_409600.append slice110_425984)).append ((slice110_442368.append slice110_458752).append (slice110_475136.append slice110_491520)))))

private theorem slice111_0 : BitSieve.Slice trialDivisors layout 111 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_16384 : BitSieve.Slice trialDivisors layout 111 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_32768 : BitSieve.Slice trialDivisors layout 111 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_49152 : BitSieve.Slice trialDivisors layout 111 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_65536 : BitSieve.Slice trialDivisors layout 111 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_81920 : BitSieve.Slice trialDivisors layout 111 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_98304 : BitSieve.Slice trialDivisors layout 111 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_114688 : BitSieve.Slice trialDivisors layout 111 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_131072 : BitSieve.Slice trialDivisors layout 111 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_147456 : BitSieve.Slice trialDivisors layout 111 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_163840 : BitSieve.Slice trialDivisors layout 111 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_180224 : BitSieve.Slice trialDivisors layout 111 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_196608 : BitSieve.Slice trialDivisors layout 111 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_212992 : BitSieve.Slice trialDivisors layout 111 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_229376 : BitSieve.Slice trialDivisors layout 111 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_245760 : BitSieve.Slice trialDivisors layout 111 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_262144 : BitSieve.Slice trialDivisors layout 111 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_278528 : BitSieve.Slice trialDivisors layout 111 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_294912 : BitSieve.Slice trialDivisors layout 111 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_311296 : BitSieve.Slice trialDivisors layout 111 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_327680 : BitSieve.Slice trialDivisors layout 111 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_344064 : BitSieve.Slice trialDivisors layout 111 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_360448 : BitSieve.Slice trialDivisors layout 111 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_376832 : BitSieve.Slice trialDivisors layout 111 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_393216 : BitSieve.Slice trialDivisors layout 111 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_409600 : BitSieve.Slice trialDivisors layout 111 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_425984 : BitSieve.Slice trialDivisors layout 111 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_442368 : BitSieve.Slice trialDivisors layout 111 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_458752 : BitSieve.Slice trialDivisors layout 111 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_475136 : BitSieve.Slice trialDivisors layout 111 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice111_491520 : BitSieve.Slice trialDivisors layout 111 491520 12567 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask111 : layout.CheckedRange 111 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 504087) (by decide +kernel) ((((slice111_0.append (slice111_16384.append slice111_32768)).append ((slice111_49152.append slice111_65536).append (slice111_81920.append slice111_98304))).append (((slice111_114688.append slice111_131072).append (slice111_147456.append slice111_163840)).append ((slice111_180224.append slice111_196608).append (slice111_212992.append slice111_229376)))).append ((((slice111_245760.append slice111_262144).append (slice111_278528.append slice111_294912)).append ((slice111_311296.append slice111_327680).append (slice111_344064.append slice111_360448))).append (((slice111_376832.append slice111_393216).append (slice111_409600.append slice111_425984)).append ((slice111_442368.append slice111_458752).append (slice111_475136.append slice111_491520)))))

theorem windowRange104 : layout.CheckedRange 104 8 :=
  (((mask104.append mask105).append (mask106.append mask107)).append ((mask108.append mask109).append (mask110.append mask111)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart29
