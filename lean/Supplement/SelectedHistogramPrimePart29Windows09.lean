module

public import Supplement.SelectedHistogramPrimePart29Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart29

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice72_0 : BitSieve.Slice trialDivisors layout 72 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_16384 : BitSieve.Slice trialDivisors layout 72 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_32768 : BitSieve.Slice trialDivisors layout 72 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_49152 : BitSieve.Slice trialDivisors layout 72 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_65536 : BitSieve.Slice trialDivisors layout 72 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_81920 : BitSieve.Slice trialDivisors layout 72 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_98304 : BitSieve.Slice trialDivisors layout 72 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_114688 : BitSieve.Slice trialDivisors layout 72 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_131072 : BitSieve.Slice trialDivisors layout 72 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_147456 : BitSieve.Slice trialDivisors layout 72 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_163840 : BitSieve.Slice trialDivisors layout 72 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_180224 : BitSieve.Slice trialDivisors layout 72 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_196608 : BitSieve.Slice trialDivisors layout 72 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_212992 : BitSieve.Slice trialDivisors layout 72 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_229376 : BitSieve.Slice trialDivisors layout 72 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_245760 : BitSieve.Slice trialDivisors layout 72 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_262144 : BitSieve.Slice trialDivisors layout 72 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_278528 : BitSieve.Slice trialDivisors layout 72 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_294912 : BitSieve.Slice trialDivisors layout 72 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_311296 : BitSieve.Slice trialDivisors layout 72 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_327680 : BitSieve.Slice trialDivisors layout 72 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_344064 : BitSieve.Slice trialDivisors layout 72 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_360448 : BitSieve.Slice trialDivisors layout 72 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_376832 : BitSieve.Slice trialDivisors layout 72 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_393216 : BitSieve.Slice trialDivisors layout 72 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_409600 : BitSieve.Slice trialDivisors layout 72 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_425984 : BitSieve.Slice trialDivisors layout 72 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_442368 : BitSieve.Slice trialDivisors layout 72 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_458752 : BitSieve.Slice trialDivisors layout 72 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice72_475136 : BitSieve.Slice trialDivisors layout 72 475136 9679 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask72 : layout.CheckedRange 72 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 484815) (by decide +kernel) ((((slice72_0.append (slice72_16384.append slice72_32768)).append ((slice72_49152.append slice72_65536).append (slice72_81920.append slice72_98304))).append (((slice72_114688.append slice72_131072).append (slice72_147456.append slice72_163840)).append ((slice72_180224.append slice72_196608).append (slice72_212992.append slice72_229376)))).append (((slice72_245760.append (slice72_262144.append slice72_278528)).append ((slice72_294912.append slice72_311296).append (slice72_327680.append slice72_344064))).append (((slice72_360448.append slice72_376832).append (slice72_393216.append slice72_409600)).append ((slice72_425984.append slice72_442368).append (slice72_458752.append slice72_475136)))))

private theorem slice73_0 : BitSieve.Slice trialDivisors layout 73 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_16384 : BitSieve.Slice trialDivisors layout 73 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_32768 : BitSieve.Slice trialDivisors layout 73 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_49152 : BitSieve.Slice trialDivisors layout 73 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_65536 : BitSieve.Slice trialDivisors layout 73 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_81920 : BitSieve.Slice trialDivisors layout 73 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_98304 : BitSieve.Slice trialDivisors layout 73 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_114688 : BitSieve.Slice trialDivisors layout 73 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_131072 : BitSieve.Slice trialDivisors layout 73 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_147456 : BitSieve.Slice trialDivisors layout 73 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_163840 : BitSieve.Slice trialDivisors layout 73 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_180224 : BitSieve.Slice trialDivisors layout 73 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_196608 : BitSieve.Slice trialDivisors layout 73 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_212992 : BitSieve.Slice trialDivisors layout 73 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_229376 : BitSieve.Slice trialDivisors layout 73 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_245760 : BitSieve.Slice trialDivisors layout 73 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_262144 : BitSieve.Slice trialDivisors layout 73 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_278528 : BitSieve.Slice trialDivisors layout 73 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_294912 : BitSieve.Slice trialDivisors layout 73 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_311296 : BitSieve.Slice trialDivisors layout 73 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_327680 : BitSieve.Slice trialDivisors layout 73 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_344064 : BitSieve.Slice trialDivisors layout 73 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_360448 : BitSieve.Slice trialDivisors layout 73 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_376832 : BitSieve.Slice trialDivisors layout 73 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_393216 : BitSieve.Slice trialDivisors layout 73 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_409600 : BitSieve.Slice trialDivisors layout 73 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_425984 : BitSieve.Slice trialDivisors layout 73 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_442368 : BitSieve.Slice trialDivisors layout 73 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_458752 : BitSieve.Slice trialDivisors layout 73 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice73_475136 : BitSieve.Slice trialDivisors layout 73 475136 10164 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask73 : layout.CheckedRange 73 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 485300) (by decide +kernel) ((((slice73_0.append (slice73_16384.append slice73_32768)).append ((slice73_49152.append slice73_65536).append (slice73_81920.append slice73_98304))).append (((slice73_114688.append slice73_131072).append (slice73_147456.append slice73_163840)).append ((slice73_180224.append slice73_196608).append (slice73_212992.append slice73_229376)))).append (((slice73_245760.append (slice73_262144.append slice73_278528)).append ((slice73_294912.append slice73_311296).append (slice73_327680.append slice73_344064))).append (((slice73_360448.append slice73_376832).append (slice73_393216.append slice73_409600)).append ((slice73_425984.append slice73_442368).append (slice73_458752.append slice73_475136)))))

private theorem slice74_0 : BitSieve.Slice trialDivisors layout 74 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_16384 : BitSieve.Slice trialDivisors layout 74 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_32768 : BitSieve.Slice trialDivisors layout 74 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_49152 : BitSieve.Slice trialDivisors layout 74 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_65536 : BitSieve.Slice trialDivisors layout 74 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_81920 : BitSieve.Slice trialDivisors layout 74 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_98304 : BitSieve.Slice trialDivisors layout 74 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_114688 : BitSieve.Slice trialDivisors layout 74 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_131072 : BitSieve.Slice trialDivisors layout 74 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_147456 : BitSieve.Slice trialDivisors layout 74 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_163840 : BitSieve.Slice trialDivisors layout 74 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_180224 : BitSieve.Slice trialDivisors layout 74 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_196608 : BitSieve.Slice trialDivisors layout 74 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_212992 : BitSieve.Slice trialDivisors layout 74 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_229376 : BitSieve.Slice trialDivisors layout 74 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_245760 : BitSieve.Slice trialDivisors layout 74 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_262144 : BitSieve.Slice trialDivisors layout 74 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_278528 : BitSieve.Slice trialDivisors layout 74 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_294912 : BitSieve.Slice trialDivisors layout 74 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_311296 : BitSieve.Slice trialDivisors layout 74 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_327680 : BitSieve.Slice trialDivisors layout 74 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_344064 : BitSieve.Slice trialDivisors layout 74 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_360448 : BitSieve.Slice trialDivisors layout 74 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_376832 : BitSieve.Slice trialDivisors layout 74 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_393216 : BitSieve.Slice trialDivisors layout 74 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_409600 : BitSieve.Slice trialDivisors layout 74 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_425984 : BitSieve.Slice trialDivisors layout 74 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_442368 : BitSieve.Slice trialDivisors layout 74 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_458752 : BitSieve.Slice trialDivisors layout 74 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice74_475136 : BitSieve.Slice trialDivisors layout 74 475136 10650 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask74 : layout.CheckedRange 74 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 485786) (by decide +kernel) ((((slice74_0.append (slice74_16384.append slice74_32768)).append ((slice74_49152.append slice74_65536).append (slice74_81920.append slice74_98304))).append (((slice74_114688.append slice74_131072).append (slice74_147456.append slice74_163840)).append ((slice74_180224.append slice74_196608).append (slice74_212992.append slice74_229376)))).append (((slice74_245760.append (slice74_262144.append slice74_278528)).append ((slice74_294912.append slice74_311296).append (slice74_327680.append slice74_344064))).append (((slice74_360448.append slice74_376832).append (slice74_393216.append slice74_409600)).append ((slice74_425984.append slice74_442368).append (slice74_458752.append slice74_475136)))))

private theorem slice75_0 : BitSieve.Slice trialDivisors layout 75 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_16384 : BitSieve.Slice trialDivisors layout 75 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_32768 : BitSieve.Slice trialDivisors layout 75 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_49152 : BitSieve.Slice trialDivisors layout 75 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_65536 : BitSieve.Slice trialDivisors layout 75 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_81920 : BitSieve.Slice trialDivisors layout 75 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_98304 : BitSieve.Slice trialDivisors layout 75 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_114688 : BitSieve.Slice trialDivisors layout 75 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_131072 : BitSieve.Slice trialDivisors layout 75 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_147456 : BitSieve.Slice trialDivisors layout 75 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_163840 : BitSieve.Slice trialDivisors layout 75 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_180224 : BitSieve.Slice trialDivisors layout 75 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_196608 : BitSieve.Slice trialDivisors layout 75 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_212992 : BitSieve.Slice trialDivisors layout 75 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_229376 : BitSieve.Slice trialDivisors layout 75 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_245760 : BitSieve.Slice trialDivisors layout 75 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_262144 : BitSieve.Slice trialDivisors layout 75 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_278528 : BitSieve.Slice trialDivisors layout 75 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_294912 : BitSieve.Slice trialDivisors layout 75 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_311296 : BitSieve.Slice trialDivisors layout 75 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_327680 : BitSieve.Slice trialDivisors layout 75 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_344064 : BitSieve.Slice trialDivisors layout 75 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_360448 : BitSieve.Slice trialDivisors layout 75 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_376832 : BitSieve.Slice trialDivisors layout 75 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_393216 : BitSieve.Slice trialDivisors layout 75 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_409600 : BitSieve.Slice trialDivisors layout 75 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_425984 : BitSieve.Slice trialDivisors layout 75 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_442368 : BitSieve.Slice trialDivisors layout 75 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_458752 : BitSieve.Slice trialDivisors layout 75 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice75_475136 : BitSieve.Slice trialDivisors layout 75 475136 11135 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask75 : layout.CheckedRange 75 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 486271) (by decide +kernel) ((((slice75_0.append (slice75_16384.append slice75_32768)).append ((slice75_49152.append slice75_65536).append (slice75_81920.append slice75_98304))).append (((slice75_114688.append slice75_131072).append (slice75_147456.append slice75_163840)).append ((slice75_180224.append slice75_196608).append (slice75_212992.append slice75_229376)))).append (((slice75_245760.append (slice75_262144.append slice75_278528)).append ((slice75_294912.append slice75_311296).append (slice75_327680.append slice75_344064))).append (((slice75_360448.append slice75_376832).append (slice75_393216.append slice75_409600)).append ((slice75_425984.append slice75_442368).append (slice75_458752.append slice75_475136)))))

private theorem slice76_0 : BitSieve.Slice trialDivisors layout 76 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_16384 : BitSieve.Slice trialDivisors layout 76 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_32768 : BitSieve.Slice trialDivisors layout 76 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_49152 : BitSieve.Slice trialDivisors layout 76 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_65536 : BitSieve.Slice trialDivisors layout 76 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_81920 : BitSieve.Slice trialDivisors layout 76 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_98304 : BitSieve.Slice trialDivisors layout 76 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_114688 : BitSieve.Slice trialDivisors layout 76 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_131072 : BitSieve.Slice trialDivisors layout 76 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_147456 : BitSieve.Slice trialDivisors layout 76 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_163840 : BitSieve.Slice trialDivisors layout 76 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_180224 : BitSieve.Slice trialDivisors layout 76 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_196608 : BitSieve.Slice trialDivisors layout 76 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_212992 : BitSieve.Slice trialDivisors layout 76 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_229376 : BitSieve.Slice trialDivisors layout 76 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_245760 : BitSieve.Slice trialDivisors layout 76 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_262144 : BitSieve.Slice trialDivisors layout 76 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_278528 : BitSieve.Slice trialDivisors layout 76 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_294912 : BitSieve.Slice trialDivisors layout 76 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_311296 : BitSieve.Slice trialDivisors layout 76 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_327680 : BitSieve.Slice trialDivisors layout 76 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_344064 : BitSieve.Slice trialDivisors layout 76 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_360448 : BitSieve.Slice trialDivisors layout 76 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_376832 : BitSieve.Slice trialDivisors layout 76 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_393216 : BitSieve.Slice trialDivisors layout 76 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_409600 : BitSieve.Slice trialDivisors layout 76 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_425984 : BitSieve.Slice trialDivisors layout 76 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_442368 : BitSieve.Slice trialDivisors layout 76 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_458752 : BitSieve.Slice trialDivisors layout 76 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice76_475136 : BitSieve.Slice trialDivisors layout 76 475136 11621 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask76 : layout.CheckedRange 76 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 486757) (by decide +kernel) ((((slice76_0.append (slice76_16384.append slice76_32768)).append ((slice76_49152.append slice76_65536).append (slice76_81920.append slice76_98304))).append (((slice76_114688.append slice76_131072).append (slice76_147456.append slice76_163840)).append ((slice76_180224.append slice76_196608).append (slice76_212992.append slice76_229376)))).append (((slice76_245760.append (slice76_262144.append slice76_278528)).append ((slice76_294912.append slice76_311296).append (slice76_327680.append slice76_344064))).append (((slice76_360448.append slice76_376832).append (slice76_393216.append slice76_409600)).append ((slice76_425984.append slice76_442368).append (slice76_458752.append slice76_475136)))))

private theorem slice77_0 : BitSieve.Slice trialDivisors layout 77 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_16384 : BitSieve.Slice trialDivisors layout 77 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_32768 : BitSieve.Slice trialDivisors layout 77 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_49152 : BitSieve.Slice trialDivisors layout 77 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_65536 : BitSieve.Slice trialDivisors layout 77 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_81920 : BitSieve.Slice trialDivisors layout 77 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_98304 : BitSieve.Slice trialDivisors layout 77 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_114688 : BitSieve.Slice trialDivisors layout 77 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_131072 : BitSieve.Slice trialDivisors layout 77 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_147456 : BitSieve.Slice trialDivisors layout 77 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_163840 : BitSieve.Slice trialDivisors layout 77 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_180224 : BitSieve.Slice trialDivisors layout 77 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_196608 : BitSieve.Slice trialDivisors layout 77 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_212992 : BitSieve.Slice trialDivisors layout 77 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_229376 : BitSieve.Slice trialDivisors layout 77 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_245760 : BitSieve.Slice trialDivisors layout 77 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_262144 : BitSieve.Slice trialDivisors layout 77 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_278528 : BitSieve.Slice trialDivisors layout 77 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_294912 : BitSieve.Slice trialDivisors layout 77 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_311296 : BitSieve.Slice trialDivisors layout 77 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_327680 : BitSieve.Slice trialDivisors layout 77 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_344064 : BitSieve.Slice trialDivisors layout 77 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_360448 : BitSieve.Slice trialDivisors layout 77 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_376832 : BitSieve.Slice trialDivisors layout 77 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_393216 : BitSieve.Slice trialDivisors layout 77 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_409600 : BitSieve.Slice trialDivisors layout 77 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_425984 : BitSieve.Slice trialDivisors layout 77 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_442368 : BitSieve.Slice trialDivisors layout 77 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_458752 : BitSieve.Slice trialDivisors layout 77 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice77_475136 : BitSieve.Slice trialDivisors layout 77 475136 12108 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask77 : layout.CheckedRange 77 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 487244) (by decide +kernel) ((((slice77_0.append (slice77_16384.append slice77_32768)).append ((slice77_49152.append slice77_65536).append (slice77_81920.append slice77_98304))).append (((slice77_114688.append slice77_131072).append (slice77_147456.append slice77_163840)).append ((slice77_180224.append slice77_196608).append (slice77_212992.append slice77_229376)))).append (((slice77_245760.append (slice77_262144.append slice77_278528)).append ((slice77_294912.append slice77_311296).append (slice77_327680.append slice77_344064))).append (((slice77_360448.append slice77_376832).append (slice77_393216.append slice77_409600)).append ((slice77_425984.append slice77_442368).append (slice77_458752.append slice77_475136)))))

private theorem slice78_0 : BitSieve.Slice trialDivisors layout 78 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_16384 : BitSieve.Slice trialDivisors layout 78 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_32768 : BitSieve.Slice trialDivisors layout 78 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_49152 : BitSieve.Slice trialDivisors layout 78 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_65536 : BitSieve.Slice trialDivisors layout 78 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_81920 : BitSieve.Slice trialDivisors layout 78 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_98304 : BitSieve.Slice trialDivisors layout 78 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_114688 : BitSieve.Slice trialDivisors layout 78 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_131072 : BitSieve.Slice trialDivisors layout 78 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_147456 : BitSieve.Slice trialDivisors layout 78 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_163840 : BitSieve.Slice trialDivisors layout 78 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_180224 : BitSieve.Slice trialDivisors layout 78 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_196608 : BitSieve.Slice trialDivisors layout 78 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_212992 : BitSieve.Slice trialDivisors layout 78 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_229376 : BitSieve.Slice trialDivisors layout 78 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_245760 : BitSieve.Slice trialDivisors layout 78 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_262144 : BitSieve.Slice trialDivisors layout 78 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_278528 : BitSieve.Slice trialDivisors layout 78 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_294912 : BitSieve.Slice trialDivisors layout 78 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_311296 : BitSieve.Slice trialDivisors layout 78 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_327680 : BitSieve.Slice trialDivisors layout 78 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_344064 : BitSieve.Slice trialDivisors layout 78 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_360448 : BitSieve.Slice trialDivisors layout 78 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_376832 : BitSieve.Slice trialDivisors layout 78 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_393216 : BitSieve.Slice trialDivisors layout 78 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_409600 : BitSieve.Slice trialDivisors layout 78 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_425984 : BitSieve.Slice trialDivisors layout 78 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_442368 : BitSieve.Slice trialDivisors layout 78 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_458752 : BitSieve.Slice trialDivisors layout 78 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice78_475136 : BitSieve.Slice trialDivisors layout 78 475136 12596 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask78 : layout.CheckedRange 78 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 487732) (by decide +kernel) ((((slice78_0.append (slice78_16384.append slice78_32768)).append ((slice78_49152.append slice78_65536).append (slice78_81920.append slice78_98304))).append (((slice78_114688.append slice78_131072).append (slice78_147456.append slice78_163840)).append ((slice78_180224.append slice78_196608).append (slice78_212992.append slice78_229376)))).append (((slice78_245760.append (slice78_262144.append slice78_278528)).append ((slice78_294912.append slice78_311296).append (slice78_327680.append slice78_344064))).append (((slice78_360448.append slice78_376832).append (slice78_393216.append slice78_409600)).append ((slice78_425984.append slice78_442368).append (slice78_458752.append slice78_475136)))))

private theorem slice79_0 : BitSieve.Slice trialDivisors layout 79 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_16384 : BitSieve.Slice trialDivisors layout 79 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_32768 : BitSieve.Slice trialDivisors layout 79 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_49152 : BitSieve.Slice trialDivisors layout 79 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_65536 : BitSieve.Slice trialDivisors layout 79 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_81920 : BitSieve.Slice trialDivisors layout 79 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_98304 : BitSieve.Slice trialDivisors layout 79 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_114688 : BitSieve.Slice trialDivisors layout 79 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_131072 : BitSieve.Slice trialDivisors layout 79 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_147456 : BitSieve.Slice trialDivisors layout 79 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_163840 : BitSieve.Slice trialDivisors layout 79 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_180224 : BitSieve.Slice trialDivisors layout 79 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_196608 : BitSieve.Slice trialDivisors layout 79 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_212992 : BitSieve.Slice trialDivisors layout 79 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_229376 : BitSieve.Slice trialDivisors layout 79 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_245760 : BitSieve.Slice trialDivisors layout 79 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_262144 : BitSieve.Slice trialDivisors layout 79 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_278528 : BitSieve.Slice trialDivisors layout 79 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_294912 : BitSieve.Slice trialDivisors layout 79 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_311296 : BitSieve.Slice trialDivisors layout 79 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_327680 : BitSieve.Slice trialDivisors layout 79 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_344064 : BitSieve.Slice trialDivisors layout 79 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_360448 : BitSieve.Slice trialDivisors layout 79 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_376832 : BitSieve.Slice trialDivisors layout 79 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_393216 : BitSieve.Slice trialDivisors layout 79 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_409600 : BitSieve.Slice trialDivisors layout 79 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_425984 : BitSieve.Slice trialDivisors layout 79 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_442368 : BitSieve.Slice trialDivisors layout 79 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_458752 : BitSieve.Slice trialDivisors layout 79 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice79_475136 : BitSieve.Slice trialDivisors layout 79 475136 13083 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask79 : layout.CheckedRange 79 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 488219) (by decide +kernel) ((((slice79_0.append (slice79_16384.append slice79_32768)).append ((slice79_49152.append slice79_65536).append (slice79_81920.append slice79_98304))).append (((slice79_114688.append slice79_131072).append (slice79_147456.append slice79_163840)).append ((slice79_180224.append slice79_196608).append (slice79_212992.append slice79_229376)))).append (((slice79_245760.append (slice79_262144.append slice79_278528)).append ((slice79_294912.append slice79_311296).append (slice79_327680.append slice79_344064))).append (((slice79_360448.append slice79_376832).append (slice79_393216.append slice79_409600)).append ((slice79_425984.append slice79_442368).append (slice79_458752.append slice79_475136)))))

theorem windowRange72 : layout.CheckedRange 72 8 :=
  (((mask72.append mask73).append (mask74.append mask75)).append ((mask76.append mask77).append (mask78.append mask79)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart29
