module

public import Supplement.SelectedHistogramPrimePart29Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart29

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice128_0 : BitSieve.Slice trialDivisors layout 128 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_16384 : BitSieve.Slice trialDivisors layout 128 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_32768 : BitSieve.Slice trialDivisors layout 128 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_49152 : BitSieve.Slice trialDivisors layout 128 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_65536 : BitSieve.Slice trialDivisors layout 128 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_81920 : BitSieve.Slice trialDivisors layout 128 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_98304 : BitSieve.Slice trialDivisors layout 128 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_114688 : BitSieve.Slice trialDivisors layout 128 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_131072 : BitSieve.Slice trialDivisors layout 128 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_147456 : BitSieve.Slice trialDivisors layout 128 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_163840 : BitSieve.Slice trialDivisors layout 128 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_180224 : BitSieve.Slice trialDivisors layout 128 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_196608 : BitSieve.Slice trialDivisors layout 128 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_212992 : BitSieve.Slice trialDivisors layout 128 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_229376 : BitSieve.Slice trialDivisors layout 128 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_245760 : BitSieve.Slice trialDivisors layout 128 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_262144 : BitSieve.Slice trialDivisors layout 128 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_278528 : BitSieve.Slice trialDivisors layout 128 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_294912 : BitSieve.Slice trialDivisors layout 128 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_311296 : BitSieve.Slice trialDivisors layout 128 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_327680 : BitSieve.Slice trialDivisors layout 128 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_344064 : BitSieve.Slice trialDivisors layout 128 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_360448 : BitSieve.Slice trialDivisors layout 128 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_376832 : BitSieve.Slice trialDivisors layout 128 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_393216 : BitSieve.Slice trialDivisors layout 128 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_409600 : BitSieve.Slice trialDivisors layout 128 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_425984 : BitSieve.Slice trialDivisors layout 128 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_442368 : BitSieve.Slice trialDivisors layout 128 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_458752 : BitSieve.Slice trialDivisors layout 128 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_475136 : BitSieve.Slice trialDivisors layout 128 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_491520 : BitSieve.Slice trialDivisors layout 128 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice128_507904 : BitSieve.Slice trialDivisors layout 128 507904 4821 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask128 : layout.CheckedRange 128 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 512725) (by decide +kernel) (((((slice128_0.append slice128_16384).append (slice128_32768.append slice128_49152)).append ((slice128_65536.append slice128_81920).append (slice128_98304.append slice128_114688))).append (((slice128_131072.append slice128_147456).append (slice128_163840.append slice128_180224)).append ((slice128_196608.append slice128_212992).append (slice128_229376.append slice128_245760)))).append ((((slice128_262144.append slice128_278528).append (slice128_294912.append slice128_311296)).append ((slice128_327680.append slice128_344064).append (slice128_360448.append slice128_376832))).append (((slice128_393216.append slice128_409600).append (slice128_425984.append slice128_442368)).append ((slice128_458752.append slice128_475136).append (slice128_491520.append slice128_507904)))))

private theorem slice129_0 : BitSieve.Slice trialDivisors layout 129 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_16384 : BitSieve.Slice trialDivisors layout 129 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_32768 : BitSieve.Slice trialDivisors layout 129 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_49152 : BitSieve.Slice trialDivisors layout 129 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_65536 : BitSieve.Slice trialDivisors layout 129 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_81920 : BitSieve.Slice trialDivisors layout 129 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_98304 : BitSieve.Slice trialDivisors layout 129 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_114688 : BitSieve.Slice trialDivisors layout 129 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_131072 : BitSieve.Slice trialDivisors layout 129 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_147456 : BitSieve.Slice trialDivisors layout 129 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_163840 : BitSieve.Slice trialDivisors layout 129 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_180224 : BitSieve.Slice trialDivisors layout 129 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_196608 : BitSieve.Slice trialDivisors layout 129 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_212992 : BitSieve.Slice trialDivisors layout 129 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_229376 : BitSieve.Slice trialDivisors layout 129 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_245760 : BitSieve.Slice trialDivisors layout 129 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_262144 : BitSieve.Slice trialDivisors layout 129 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_278528 : BitSieve.Slice trialDivisors layout 129 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_294912 : BitSieve.Slice trialDivisors layout 129 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_311296 : BitSieve.Slice trialDivisors layout 129 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_327680 : BitSieve.Slice trialDivisors layout 129 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_344064 : BitSieve.Slice trialDivisors layout 129 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_360448 : BitSieve.Slice trialDivisors layout 129 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_376832 : BitSieve.Slice trialDivisors layout 129 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_393216 : BitSieve.Slice trialDivisors layout 129 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_409600 : BitSieve.Slice trialDivisors layout 129 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_425984 : BitSieve.Slice trialDivisors layout 129 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_442368 : BitSieve.Slice trialDivisors layout 129 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_458752 : BitSieve.Slice trialDivisors layout 129 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_475136 : BitSieve.Slice trialDivisors layout 129 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_491520 : BitSieve.Slice trialDivisors layout 129 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice129_507904 : BitSieve.Slice trialDivisors layout 129 507904 5334 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask129 : layout.CheckedRange 129 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 513238) (by decide +kernel) (((((slice129_0.append slice129_16384).append (slice129_32768.append slice129_49152)).append ((slice129_65536.append slice129_81920).append (slice129_98304.append slice129_114688))).append (((slice129_131072.append slice129_147456).append (slice129_163840.append slice129_180224)).append ((slice129_196608.append slice129_212992).append (slice129_229376.append slice129_245760)))).append ((((slice129_262144.append slice129_278528).append (slice129_294912.append slice129_311296)).append ((slice129_327680.append slice129_344064).append (slice129_360448.append slice129_376832))).append (((slice129_393216.append slice129_409600).append (slice129_425984.append slice129_442368)).append ((slice129_458752.append slice129_475136).append (slice129_491520.append slice129_507904)))))

private theorem slice130_0 : BitSieve.Slice trialDivisors layout 130 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_16384 : BitSieve.Slice trialDivisors layout 130 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_32768 : BitSieve.Slice trialDivisors layout 130 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_49152 : BitSieve.Slice trialDivisors layout 130 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_65536 : BitSieve.Slice trialDivisors layout 130 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_81920 : BitSieve.Slice trialDivisors layout 130 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_98304 : BitSieve.Slice trialDivisors layout 130 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_114688 : BitSieve.Slice trialDivisors layout 130 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_131072 : BitSieve.Slice trialDivisors layout 130 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_147456 : BitSieve.Slice trialDivisors layout 130 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_163840 : BitSieve.Slice trialDivisors layout 130 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_180224 : BitSieve.Slice trialDivisors layout 130 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_196608 : BitSieve.Slice trialDivisors layout 130 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_212992 : BitSieve.Slice trialDivisors layout 130 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_229376 : BitSieve.Slice trialDivisors layout 130 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_245760 : BitSieve.Slice trialDivisors layout 130 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_262144 : BitSieve.Slice trialDivisors layout 130 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_278528 : BitSieve.Slice trialDivisors layout 130 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_294912 : BitSieve.Slice trialDivisors layout 130 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_311296 : BitSieve.Slice trialDivisors layout 130 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_327680 : BitSieve.Slice trialDivisors layout 130 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_344064 : BitSieve.Slice trialDivisors layout 130 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_360448 : BitSieve.Slice trialDivisors layout 130 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_376832 : BitSieve.Slice trialDivisors layout 130 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_393216 : BitSieve.Slice trialDivisors layout 130 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_409600 : BitSieve.Slice trialDivisors layout 130 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_425984 : BitSieve.Slice trialDivisors layout 130 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_442368 : BitSieve.Slice trialDivisors layout 130 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_458752 : BitSieve.Slice trialDivisors layout 130 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_475136 : BitSieve.Slice trialDivisors layout 130 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_491520 : BitSieve.Slice trialDivisors layout 130 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice130_507904 : BitSieve.Slice trialDivisors layout 130 507904 5847 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask130 : layout.CheckedRange 130 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 513751) (by decide +kernel) (((((slice130_0.append slice130_16384).append (slice130_32768.append slice130_49152)).append ((slice130_65536.append slice130_81920).append (slice130_98304.append slice130_114688))).append (((slice130_131072.append slice130_147456).append (slice130_163840.append slice130_180224)).append ((slice130_196608.append slice130_212992).append (slice130_229376.append slice130_245760)))).append ((((slice130_262144.append slice130_278528).append (slice130_294912.append slice130_311296)).append ((slice130_327680.append slice130_344064).append (slice130_360448.append slice130_376832))).append (((slice130_393216.append slice130_409600).append (slice130_425984.append slice130_442368)).append ((slice130_458752.append slice130_475136).append (slice130_491520.append slice130_507904)))))

private theorem slice131_0 : BitSieve.Slice trialDivisors layout 131 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_16384 : BitSieve.Slice trialDivisors layout 131 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_32768 : BitSieve.Slice trialDivisors layout 131 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_49152 : BitSieve.Slice trialDivisors layout 131 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_65536 : BitSieve.Slice trialDivisors layout 131 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_81920 : BitSieve.Slice trialDivisors layout 131 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_98304 : BitSieve.Slice trialDivisors layout 131 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_114688 : BitSieve.Slice trialDivisors layout 131 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_131072 : BitSieve.Slice trialDivisors layout 131 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_147456 : BitSieve.Slice trialDivisors layout 131 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_163840 : BitSieve.Slice trialDivisors layout 131 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_180224 : BitSieve.Slice trialDivisors layout 131 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_196608 : BitSieve.Slice trialDivisors layout 131 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_212992 : BitSieve.Slice trialDivisors layout 131 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_229376 : BitSieve.Slice trialDivisors layout 131 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_245760 : BitSieve.Slice trialDivisors layout 131 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_262144 : BitSieve.Slice trialDivisors layout 131 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_278528 : BitSieve.Slice trialDivisors layout 131 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_294912 : BitSieve.Slice trialDivisors layout 131 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_311296 : BitSieve.Slice trialDivisors layout 131 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_327680 : BitSieve.Slice trialDivisors layout 131 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_344064 : BitSieve.Slice trialDivisors layout 131 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_360448 : BitSieve.Slice trialDivisors layout 131 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_376832 : BitSieve.Slice trialDivisors layout 131 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_393216 : BitSieve.Slice trialDivisors layout 131 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_409600 : BitSieve.Slice trialDivisors layout 131 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_425984 : BitSieve.Slice trialDivisors layout 131 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_442368 : BitSieve.Slice trialDivisors layout 131 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_458752 : BitSieve.Slice trialDivisors layout 131 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_475136 : BitSieve.Slice trialDivisors layout 131 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_491520 : BitSieve.Slice trialDivisors layout 131 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice131_507904 : BitSieve.Slice trialDivisors layout 131 507904 6361 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask131 : layout.CheckedRange 131 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 514265) (by decide +kernel) (((((slice131_0.append slice131_16384).append (slice131_32768.append slice131_49152)).append ((slice131_65536.append slice131_81920).append (slice131_98304.append slice131_114688))).append (((slice131_131072.append slice131_147456).append (slice131_163840.append slice131_180224)).append ((slice131_196608.append slice131_212992).append (slice131_229376.append slice131_245760)))).append ((((slice131_262144.append slice131_278528).append (slice131_294912.append slice131_311296)).append ((slice131_327680.append slice131_344064).append (slice131_360448.append slice131_376832))).append (((slice131_393216.append slice131_409600).append (slice131_425984.append slice131_442368)).append ((slice131_458752.append slice131_475136).append (slice131_491520.append slice131_507904)))))

private theorem slice132_0 : BitSieve.Slice trialDivisors layout 132 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_16384 : BitSieve.Slice trialDivisors layout 132 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_32768 : BitSieve.Slice trialDivisors layout 132 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_49152 : BitSieve.Slice trialDivisors layout 132 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_65536 : BitSieve.Slice trialDivisors layout 132 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_81920 : BitSieve.Slice trialDivisors layout 132 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_98304 : BitSieve.Slice trialDivisors layout 132 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_114688 : BitSieve.Slice trialDivisors layout 132 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_131072 : BitSieve.Slice trialDivisors layout 132 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_147456 : BitSieve.Slice trialDivisors layout 132 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_163840 : BitSieve.Slice trialDivisors layout 132 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_180224 : BitSieve.Slice trialDivisors layout 132 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_196608 : BitSieve.Slice trialDivisors layout 132 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_212992 : BitSieve.Slice trialDivisors layout 132 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_229376 : BitSieve.Slice trialDivisors layout 132 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_245760 : BitSieve.Slice trialDivisors layout 132 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_262144 : BitSieve.Slice trialDivisors layout 132 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_278528 : BitSieve.Slice trialDivisors layout 132 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_294912 : BitSieve.Slice trialDivisors layout 132 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_311296 : BitSieve.Slice trialDivisors layout 132 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_327680 : BitSieve.Slice trialDivisors layout 132 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_344064 : BitSieve.Slice trialDivisors layout 132 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_360448 : BitSieve.Slice trialDivisors layout 132 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_376832 : BitSieve.Slice trialDivisors layout 132 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_393216 : BitSieve.Slice trialDivisors layout 132 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_409600 : BitSieve.Slice trialDivisors layout 132 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_425984 : BitSieve.Slice trialDivisors layout 132 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_442368 : BitSieve.Slice trialDivisors layout 132 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_458752 : BitSieve.Slice trialDivisors layout 132 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_475136 : BitSieve.Slice trialDivisors layout 132 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_491520 : BitSieve.Slice trialDivisors layout 132 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice132_507904 : BitSieve.Slice trialDivisors layout 132 507904 6875 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask132 : layout.CheckedRange 132 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 514779) (by decide +kernel) (((((slice132_0.append slice132_16384).append (slice132_32768.append slice132_49152)).append ((slice132_65536.append slice132_81920).append (slice132_98304.append slice132_114688))).append (((slice132_131072.append slice132_147456).append (slice132_163840.append slice132_180224)).append ((slice132_196608.append slice132_212992).append (slice132_229376.append slice132_245760)))).append ((((slice132_262144.append slice132_278528).append (slice132_294912.append slice132_311296)).append ((slice132_327680.append slice132_344064).append (slice132_360448.append slice132_376832))).append (((slice132_393216.append slice132_409600).append (slice132_425984.append slice132_442368)).append ((slice132_458752.append slice132_475136).append (slice132_491520.append slice132_507904)))))

private theorem slice133_0 : BitSieve.Slice trialDivisors layout 133 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_16384 : BitSieve.Slice trialDivisors layout 133 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_32768 : BitSieve.Slice trialDivisors layout 133 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_49152 : BitSieve.Slice trialDivisors layout 133 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_65536 : BitSieve.Slice trialDivisors layout 133 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_81920 : BitSieve.Slice trialDivisors layout 133 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_98304 : BitSieve.Slice trialDivisors layout 133 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_114688 : BitSieve.Slice trialDivisors layout 133 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_131072 : BitSieve.Slice trialDivisors layout 133 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_147456 : BitSieve.Slice trialDivisors layout 133 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_163840 : BitSieve.Slice trialDivisors layout 133 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_180224 : BitSieve.Slice trialDivisors layout 133 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_196608 : BitSieve.Slice trialDivisors layout 133 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_212992 : BitSieve.Slice trialDivisors layout 133 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_229376 : BitSieve.Slice trialDivisors layout 133 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_245760 : BitSieve.Slice trialDivisors layout 133 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_262144 : BitSieve.Slice trialDivisors layout 133 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_278528 : BitSieve.Slice trialDivisors layout 133 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_294912 : BitSieve.Slice trialDivisors layout 133 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_311296 : BitSieve.Slice trialDivisors layout 133 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_327680 : BitSieve.Slice trialDivisors layout 133 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_344064 : BitSieve.Slice trialDivisors layout 133 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_360448 : BitSieve.Slice trialDivisors layout 133 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_376832 : BitSieve.Slice trialDivisors layout 133 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_393216 : BitSieve.Slice trialDivisors layout 133 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_409600 : BitSieve.Slice trialDivisors layout 133 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_425984 : BitSieve.Slice trialDivisors layout 133 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_442368 : BitSieve.Slice trialDivisors layout 133 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_458752 : BitSieve.Slice trialDivisors layout 133 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_475136 : BitSieve.Slice trialDivisors layout 133 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_491520 : BitSieve.Slice trialDivisors layout 133 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice133_507904 : BitSieve.Slice trialDivisors layout 133 507904 7390 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask133 : layout.CheckedRange 133 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 515294) (by decide +kernel) (((((slice133_0.append slice133_16384).append (slice133_32768.append slice133_49152)).append ((slice133_65536.append slice133_81920).append (slice133_98304.append slice133_114688))).append (((slice133_131072.append slice133_147456).append (slice133_163840.append slice133_180224)).append ((slice133_196608.append slice133_212992).append (slice133_229376.append slice133_245760)))).append ((((slice133_262144.append slice133_278528).append (slice133_294912.append slice133_311296)).append ((slice133_327680.append slice133_344064).append (slice133_360448.append slice133_376832))).append (((slice133_393216.append slice133_409600).append (slice133_425984.append slice133_442368)).append ((slice133_458752.append slice133_475136).append (slice133_491520.append slice133_507904)))))

private theorem slice134_0 : BitSieve.Slice trialDivisors layout 134 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_16384 : BitSieve.Slice trialDivisors layout 134 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_32768 : BitSieve.Slice trialDivisors layout 134 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_49152 : BitSieve.Slice trialDivisors layout 134 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_65536 : BitSieve.Slice trialDivisors layout 134 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_81920 : BitSieve.Slice trialDivisors layout 134 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_98304 : BitSieve.Slice trialDivisors layout 134 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_114688 : BitSieve.Slice trialDivisors layout 134 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_131072 : BitSieve.Slice trialDivisors layout 134 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_147456 : BitSieve.Slice trialDivisors layout 134 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_163840 : BitSieve.Slice trialDivisors layout 134 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_180224 : BitSieve.Slice trialDivisors layout 134 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_196608 : BitSieve.Slice trialDivisors layout 134 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_212992 : BitSieve.Slice trialDivisors layout 134 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_229376 : BitSieve.Slice trialDivisors layout 134 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_245760 : BitSieve.Slice trialDivisors layout 134 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_262144 : BitSieve.Slice trialDivisors layout 134 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_278528 : BitSieve.Slice trialDivisors layout 134 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_294912 : BitSieve.Slice trialDivisors layout 134 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_311296 : BitSieve.Slice trialDivisors layout 134 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_327680 : BitSieve.Slice trialDivisors layout 134 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_344064 : BitSieve.Slice trialDivisors layout 134 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_360448 : BitSieve.Slice trialDivisors layout 134 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_376832 : BitSieve.Slice trialDivisors layout 134 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_393216 : BitSieve.Slice trialDivisors layout 134 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_409600 : BitSieve.Slice trialDivisors layout 134 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_425984 : BitSieve.Slice trialDivisors layout 134 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_442368 : BitSieve.Slice trialDivisors layout 134 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_458752 : BitSieve.Slice trialDivisors layout 134 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_475136 : BitSieve.Slice trialDivisors layout 134 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_491520 : BitSieve.Slice trialDivisors layout 134 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice134_507904 : BitSieve.Slice trialDivisors layout 134 507904 7905 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask134 : layout.CheckedRange 134 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 515809) (by decide +kernel) (((((slice134_0.append slice134_16384).append (slice134_32768.append slice134_49152)).append ((slice134_65536.append slice134_81920).append (slice134_98304.append slice134_114688))).append (((slice134_131072.append slice134_147456).append (slice134_163840.append slice134_180224)).append ((slice134_196608.append slice134_212992).append (slice134_229376.append slice134_245760)))).append ((((slice134_262144.append slice134_278528).append (slice134_294912.append slice134_311296)).append ((slice134_327680.append slice134_344064).append (slice134_360448.append slice134_376832))).append (((slice134_393216.append slice134_409600).append (slice134_425984.append slice134_442368)).append ((slice134_458752.append slice134_475136).append (slice134_491520.append slice134_507904)))))

private theorem slice135_0 : BitSieve.Slice trialDivisors layout 135 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_16384 : BitSieve.Slice trialDivisors layout 135 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_32768 : BitSieve.Slice trialDivisors layout 135 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_49152 : BitSieve.Slice trialDivisors layout 135 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_65536 : BitSieve.Slice trialDivisors layout 135 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_81920 : BitSieve.Slice trialDivisors layout 135 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_98304 : BitSieve.Slice trialDivisors layout 135 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_114688 : BitSieve.Slice trialDivisors layout 135 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_131072 : BitSieve.Slice trialDivisors layout 135 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_147456 : BitSieve.Slice trialDivisors layout 135 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_163840 : BitSieve.Slice trialDivisors layout 135 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_180224 : BitSieve.Slice trialDivisors layout 135 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_196608 : BitSieve.Slice trialDivisors layout 135 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_212992 : BitSieve.Slice trialDivisors layout 135 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_229376 : BitSieve.Slice trialDivisors layout 135 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_245760 : BitSieve.Slice trialDivisors layout 135 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_262144 : BitSieve.Slice trialDivisors layout 135 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_278528 : BitSieve.Slice trialDivisors layout 135 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_294912 : BitSieve.Slice trialDivisors layout 135 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_311296 : BitSieve.Slice trialDivisors layout 135 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_327680 : BitSieve.Slice trialDivisors layout 135 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_344064 : BitSieve.Slice trialDivisors layout 135 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_360448 : BitSieve.Slice trialDivisors layout 135 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_376832 : BitSieve.Slice trialDivisors layout 135 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_393216 : BitSieve.Slice trialDivisors layout 135 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_409600 : BitSieve.Slice trialDivisors layout 135 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_425984 : BitSieve.Slice trialDivisors layout 135 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_442368 : BitSieve.Slice trialDivisors layout 135 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_458752 : BitSieve.Slice trialDivisors layout 135 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_475136 : BitSieve.Slice trialDivisors layout 135 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_491520 : BitSieve.Slice trialDivisors layout 135 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice135_507904 : BitSieve.Slice trialDivisors layout 135 507904 8421 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask135 : layout.CheckedRange 135 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 516325) (by decide +kernel) (((((slice135_0.append slice135_16384).append (slice135_32768.append slice135_49152)).append ((slice135_65536.append slice135_81920).append (slice135_98304.append slice135_114688))).append (((slice135_131072.append slice135_147456).append (slice135_163840.append slice135_180224)).append ((slice135_196608.append slice135_212992).append (slice135_229376.append slice135_245760)))).append ((((slice135_262144.append slice135_278528).append (slice135_294912.append slice135_311296)).append ((slice135_327680.append slice135_344064).append (slice135_360448.append slice135_376832))).append (((slice135_393216.append slice135_409600).append (slice135_425984.append slice135_442368)).append ((slice135_458752.append slice135_475136).append (slice135_491520.append slice135_507904)))))

theorem windowRange128 : layout.CheckedRange 128 8 :=
  (((mask128.append mask129).append (mask130.append mask131)).append ((mask132.append mask133).append (mask134.append mask135)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart29
