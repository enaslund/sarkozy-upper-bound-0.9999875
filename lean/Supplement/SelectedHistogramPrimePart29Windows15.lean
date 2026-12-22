module

public import Supplement.SelectedHistogramPrimePart29Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart29

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice120_0 : BitSieve.Slice trialDivisors layout 120 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_16384 : BitSieve.Slice trialDivisors layout 120 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_32768 : BitSieve.Slice trialDivisors layout 120 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_49152 : BitSieve.Slice trialDivisors layout 120 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_65536 : BitSieve.Slice trialDivisors layout 120 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_81920 : BitSieve.Slice trialDivisors layout 120 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_98304 : BitSieve.Slice trialDivisors layout 120 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_114688 : BitSieve.Slice trialDivisors layout 120 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_131072 : BitSieve.Slice trialDivisors layout 120 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_147456 : BitSieve.Slice trialDivisors layout 120 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_163840 : BitSieve.Slice trialDivisors layout 120 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_180224 : BitSieve.Slice trialDivisors layout 120 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_196608 : BitSieve.Slice trialDivisors layout 120 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_212992 : BitSieve.Slice trialDivisors layout 120 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_229376 : BitSieve.Slice trialDivisors layout 120 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_245760 : BitSieve.Slice trialDivisors layout 120 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_262144 : BitSieve.Slice trialDivisors layout 120 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_278528 : BitSieve.Slice trialDivisors layout 120 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_294912 : BitSieve.Slice trialDivisors layout 120 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_311296 : BitSieve.Slice trialDivisors layout 120 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_327680 : BitSieve.Slice trialDivisors layout 120 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_344064 : BitSieve.Slice trialDivisors layout 120 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_360448 : BitSieve.Slice trialDivisors layout 120 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_376832 : BitSieve.Slice trialDivisors layout 120 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_393216 : BitSieve.Slice trialDivisors layout 120 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_409600 : BitSieve.Slice trialDivisors layout 120 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_425984 : BitSieve.Slice trialDivisors layout 120 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_442368 : BitSieve.Slice trialDivisors layout 120 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_458752 : BitSieve.Slice trialDivisors layout 120 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_475136 : BitSieve.Slice trialDivisors layout 120 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_491520 : BitSieve.Slice trialDivisors layout 120 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice120_507904 : BitSieve.Slice trialDivisors layout 120 507904 738 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask120 : layout.CheckedRange 120 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 508642) (by decide +kernel) (((((slice120_0.append slice120_16384).append (slice120_32768.append slice120_49152)).append ((slice120_65536.append slice120_81920).append (slice120_98304.append slice120_114688))).append (((slice120_131072.append slice120_147456).append (slice120_163840.append slice120_180224)).append ((slice120_196608.append slice120_212992).append (slice120_229376.append slice120_245760)))).append ((((slice120_262144.append slice120_278528).append (slice120_294912.append slice120_311296)).append ((slice120_327680.append slice120_344064).append (slice120_360448.append slice120_376832))).append (((slice120_393216.append slice120_409600).append (slice120_425984.append slice120_442368)).append ((slice120_458752.append slice120_475136).append (slice120_491520.append slice120_507904)))))

private theorem slice121_0 : BitSieve.Slice trialDivisors layout 121 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_16384 : BitSieve.Slice trialDivisors layout 121 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_32768 : BitSieve.Slice trialDivisors layout 121 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_49152 : BitSieve.Slice trialDivisors layout 121 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_65536 : BitSieve.Slice trialDivisors layout 121 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_81920 : BitSieve.Slice trialDivisors layout 121 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_98304 : BitSieve.Slice trialDivisors layout 121 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_114688 : BitSieve.Slice trialDivisors layout 121 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_131072 : BitSieve.Slice trialDivisors layout 121 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_147456 : BitSieve.Slice trialDivisors layout 121 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_163840 : BitSieve.Slice trialDivisors layout 121 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_180224 : BitSieve.Slice trialDivisors layout 121 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_196608 : BitSieve.Slice trialDivisors layout 121 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_212992 : BitSieve.Slice trialDivisors layout 121 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_229376 : BitSieve.Slice trialDivisors layout 121 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_245760 : BitSieve.Slice trialDivisors layout 121 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_262144 : BitSieve.Slice trialDivisors layout 121 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_278528 : BitSieve.Slice trialDivisors layout 121 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_294912 : BitSieve.Slice trialDivisors layout 121 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_311296 : BitSieve.Slice trialDivisors layout 121 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_327680 : BitSieve.Slice trialDivisors layout 121 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_344064 : BitSieve.Slice trialDivisors layout 121 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_360448 : BitSieve.Slice trialDivisors layout 121 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_376832 : BitSieve.Slice trialDivisors layout 121 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_393216 : BitSieve.Slice trialDivisors layout 121 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_409600 : BitSieve.Slice trialDivisors layout 121 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_425984 : BitSieve.Slice trialDivisors layout 121 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_442368 : BitSieve.Slice trialDivisors layout 121 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_458752 : BitSieve.Slice trialDivisors layout 121 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_475136 : BitSieve.Slice trialDivisors layout 121 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_491520 : BitSieve.Slice trialDivisors layout 121 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice121_507904 : BitSieve.Slice trialDivisors layout 121 507904 1247 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask121 : layout.CheckedRange 121 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 509151) (by decide +kernel) (((((slice121_0.append slice121_16384).append (slice121_32768.append slice121_49152)).append ((slice121_65536.append slice121_81920).append (slice121_98304.append slice121_114688))).append (((slice121_131072.append slice121_147456).append (slice121_163840.append slice121_180224)).append ((slice121_196608.append slice121_212992).append (slice121_229376.append slice121_245760)))).append ((((slice121_262144.append slice121_278528).append (slice121_294912.append slice121_311296)).append ((slice121_327680.append slice121_344064).append (slice121_360448.append slice121_376832))).append (((slice121_393216.append slice121_409600).append (slice121_425984.append slice121_442368)).append ((slice121_458752.append slice121_475136).append (slice121_491520.append slice121_507904)))))

private theorem slice122_0 : BitSieve.Slice trialDivisors layout 122 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_16384 : BitSieve.Slice trialDivisors layout 122 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_32768 : BitSieve.Slice trialDivisors layout 122 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_49152 : BitSieve.Slice trialDivisors layout 122 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_65536 : BitSieve.Slice trialDivisors layout 122 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_81920 : BitSieve.Slice trialDivisors layout 122 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_98304 : BitSieve.Slice trialDivisors layout 122 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_114688 : BitSieve.Slice trialDivisors layout 122 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_131072 : BitSieve.Slice trialDivisors layout 122 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_147456 : BitSieve.Slice trialDivisors layout 122 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_163840 : BitSieve.Slice trialDivisors layout 122 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_180224 : BitSieve.Slice trialDivisors layout 122 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_196608 : BitSieve.Slice trialDivisors layout 122 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_212992 : BitSieve.Slice trialDivisors layout 122 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_229376 : BitSieve.Slice trialDivisors layout 122 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_245760 : BitSieve.Slice trialDivisors layout 122 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_262144 : BitSieve.Slice trialDivisors layout 122 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_278528 : BitSieve.Slice trialDivisors layout 122 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_294912 : BitSieve.Slice trialDivisors layout 122 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_311296 : BitSieve.Slice trialDivisors layout 122 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_327680 : BitSieve.Slice trialDivisors layout 122 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_344064 : BitSieve.Slice trialDivisors layout 122 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_360448 : BitSieve.Slice trialDivisors layout 122 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_376832 : BitSieve.Slice trialDivisors layout 122 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_393216 : BitSieve.Slice trialDivisors layout 122 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_409600 : BitSieve.Slice trialDivisors layout 122 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_425984 : BitSieve.Slice trialDivisors layout 122 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_442368 : BitSieve.Slice trialDivisors layout 122 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_458752 : BitSieve.Slice trialDivisors layout 122 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_475136 : BitSieve.Slice trialDivisors layout 122 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_491520 : BitSieve.Slice trialDivisors layout 122 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice122_507904 : BitSieve.Slice trialDivisors layout 122 507904 1755 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask122 : layout.CheckedRange 122 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 509659) (by decide +kernel) (((((slice122_0.append slice122_16384).append (slice122_32768.append slice122_49152)).append ((slice122_65536.append slice122_81920).append (slice122_98304.append slice122_114688))).append (((slice122_131072.append slice122_147456).append (slice122_163840.append slice122_180224)).append ((slice122_196608.append slice122_212992).append (slice122_229376.append slice122_245760)))).append ((((slice122_262144.append slice122_278528).append (slice122_294912.append slice122_311296)).append ((slice122_327680.append slice122_344064).append (slice122_360448.append slice122_376832))).append (((slice122_393216.append slice122_409600).append (slice122_425984.append slice122_442368)).append ((slice122_458752.append slice122_475136).append (slice122_491520.append slice122_507904)))))

private theorem slice123_0 : BitSieve.Slice trialDivisors layout 123 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_16384 : BitSieve.Slice trialDivisors layout 123 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_32768 : BitSieve.Slice trialDivisors layout 123 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_49152 : BitSieve.Slice trialDivisors layout 123 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_65536 : BitSieve.Slice trialDivisors layout 123 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_81920 : BitSieve.Slice trialDivisors layout 123 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_98304 : BitSieve.Slice trialDivisors layout 123 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_114688 : BitSieve.Slice trialDivisors layout 123 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_131072 : BitSieve.Slice trialDivisors layout 123 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_147456 : BitSieve.Slice trialDivisors layout 123 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_163840 : BitSieve.Slice trialDivisors layout 123 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_180224 : BitSieve.Slice trialDivisors layout 123 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_196608 : BitSieve.Slice trialDivisors layout 123 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_212992 : BitSieve.Slice trialDivisors layout 123 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_229376 : BitSieve.Slice trialDivisors layout 123 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_245760 : BitSieve.Slice trialDivisors layout 123 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_262144 : BitSieve.Slice trialDivisors layout 123 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_278528 : BitSieve.Slice trialDivisors layout 123 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_294912 : BitSieve.Slice trialDivisors layout 123 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_311296 : BitSieve.Slice trialDivisors layout 123 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_327680 : BitSieve.Slice trialDivisors layout 123 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_344064 : BitSieve.Slice trialDivisors layout 123 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_360448 : BitSieve.Slice trialDivisors layout 123 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_376832 : BitSieve.Slice trialDivisors layout 123 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_393216 : BitSieve.Slice trialDivisors layout 123 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_409600 : BitSieve.Slice trialDivisors layout 123 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_425984 : BitSieve.Slice trialDivisors layout 123 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_442368 : BitSieve.Slice trialDivisors layout 123 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_458752 : BitSieve.Slice trialDivisors layout 123 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_475136 : BitSieve.Slice trialDivisors layout 123 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_491520 : BitSieve.Slice trialDivisors layout 123 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice123_507904 : BitSieve.Slice trialDivisors layout 123 507904 2265 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask123 : layout.CheckedRange 123 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 510169) (by decide +kernel) (((((slice123_0.append slice123_16384).append (slice123_32768.append slice123_49152)).append ((slice123_65536.append slice123_81920).append (slice123_98304.append slice123_114688))).append (((slice123_131072.append slice123_147456).append (slice123_163840.append slice123_180224)).append ((slice123_196608.append slice123_212992).append (slice123_229376.append slice123_245760)))).append ((((slice123_262144.append slice123_278528).append (slice123_294912.append slice123_311296)).append ((slice123_327680.append slice123_344064).append (slice123_360448.append slice123_376832))).append (((slice123_393216.append slice123_409600).append (slice123_425984.append slice123_442368)).append ((slice123_458752.append slice123_475136).append (slice123_491520.append slice123_507904)))))

private theorem slice124_0 : BitSieve.Slice trialDivisors layout 124 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_16384 : BitSieve.Slice trialDivisors layout 124 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_32768 : BitSieve.Slice trialDivisors layout 124 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_49152 : BitSieve.Slice trialDivisors layout 124 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_65536 : BitSieve.Slice trialDivisors layout 124 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_81920 : BitSieve.Slice trialDivisors layout 124 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_98304 : BitSieve.Slice trialDivisors layout 124 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_114688 : BitSieve.Slice trialDivisors layout 124 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_131072 : BitSieve.Slice trialDivisors layout 124 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_147456 : BitSieve.Slice trialDivisors layout 124 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_163840 : BitSieve.Slice trialDivisors layout 124 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_180224 : BitSieve.Slice trialDivisors layout 124 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_196608 : BitSieve.Slice trialDivisors layout 124 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_212992 : BitSieve.Slice trialDivisors layout 124 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_229376 : BitSieve.Slice trialDivisors layout 124 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_245760 : BitSieve.Slice trialDivisors layout 124 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_262144 : BitSieve.Slice trialDivisors layout 124 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_278528 : BitSieve.Slice trialDivisors layout 124 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_294912 : BitSieve.Slice trialDivisors layout 124 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_311296 : BitSieve.Slice trialDivisors layout 124 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_327680 : BitSieve.Slice trialDivisors layout 124 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_344064 : BitSieve.Slice trialDivisors layout 124 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_360448 : BitSieve.Slice trialDivisors layout 124 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_376832 : BitSieve.Slice trialDivisors layout 124 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_393216 : BitSieve.Slice trialDivisors layout 124 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_409600 : BitSieve.Slice trialDivisors layout 124 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_425984 : BitSieve.Slice trialDivisors layout 124 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_442368 : BitSieve.Slice trialDivisors layout 124 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_458752 : BitSieve.Slice trialDivisors layout 124 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_475136 : BitSieve.Slice trialDivisors layout 124 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_491520 : BitSieve.Slice trialDivisors layout 124 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice124_507904 : BitSieve.Slice trialDivisors layout 124 507904 2776 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask124 : layout.CheckedRange 124 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 510680) (by decide +kernel) (((((slice124_0.append slice124_16384).append (slice124_32768.append slice124_49152)).append ((slice124_65536.append slice124_81920).append (slice124_98304.append slice124_114688))).append (((slice124_131072.append slice124_147456).append (slice124_163840.append slice124_180224)).append ((slice124_196608.append slice124_212992).append (slice124_229376.append slice124_245760)))).append ((((slice124_262144.append slice124_278528).append (slice124_294912.append slice124_311296)).append ((slice124_327680.append slice124_344064).append (slice124_360448.append slice124_376832))).append (((slice124_393216.append slice124_409600).append (slice124_425984.append slice124_442368)).append ((slice124_458752.append slice124_475136).append (slice124_491520.append slice124_507904)))))

private theorem slice125_0 : BitSieve.Slice trialDivisors layout 125 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_16384 : BitSieve.Slice trialDivisors layout 125 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_32768 : BitSieve.Slice trialDivisors layout 125 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_49152 : BitSieve.Slice trialDivisors layout 125 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_65536 : BitSieve.Slice trialDivisors layout 125 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_81920 : BitSieve.Slice trialDivisors layout 125 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_98304 : BitSieve.Slice trialDivisors layout 125 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_114688 : BitSieve.Slice trialDivisors layout 125 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_131072 : BitSieve.Slice trialDivisors layout 125 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_147456 : BitSieve.Slice trialDivisors layout 125 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_163840 : BitSieve.Slice trialDivisors layout 125 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_180224 : BitSieve.Slice trialDivisors layout 125 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_196608 : BitSieve.Slice trialDivisors layout 125 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_212992 : BitSieve.Slice trialDivisors layout 125 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_229376 : BitSieve.Slice trialDivisors layout 125 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_245760 : BitSieve.Slice trialDivisors layout 125 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_262144 : BitSieve.Slice trialDivisors layout 125 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_278528 : BitSieve.Slice trialDivisors layout 125 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_294912 : BitSieve.Slice trialDivisors layout 125 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_311296 : BitSieve.Slice trialDivisors layout 125 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_327680 : BitSieve.Slice trialDivisors layout 125 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_344064 : BitSieve.Slice trialDivisors layout 125 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_360448 : BitSieve.Slice trialDivisors layout 125 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_376832 : BitSieve.Slice trialDivisors layout 125 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_393216 : BitSieve.Slice trialDivisors layout 125 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_409600 : BitSieve.Slice trialDivisors layout 125 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_425984 : BitSieve.Slice trialDivisors layout 125 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_442368 : BitSieve.Slice trialDivisors layout 125 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_458752 : BitSieve.Slice trialDivisors layout 125 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_475136 : BitSieve.Slice trialDivisors layout 125 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_491520 : BitSieve.Slice trialDivisors layout 125 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice125_507904 : BitSieve.Slice trialDivisors layout 125 507904 3286 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask125 : layout.CheckedRange 125 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 511190) (by decide +kernel) (((((slice125_0.append slice125_16384).append (slice125_32768.append slice125_49152)).append ((slice125_65536.append slice125_81920).append (slice125_98304.append slice125_114688))).append (((slice125_131072.append slice125_147456).append (slice125_163840.append slice125_180224)).append ((slice125_196608.append slice125_212992).append (slice125_229376.append slice125_245760)))).append ((((slice125_262144.append slice125_278528).append (slice125_294912.append slice125_311296)).append ((slice125_327680.append slice125_344064).append (slice125_360448.append slice125_376832))).append (((slice125_393216.append slice125_409600).append (slice125_425984.append slice125_442368)).append ((slice125_458752.append slice125_475136).append (slice125_491520.append slice125_507904)))))

private theorem slice126_0 : BitSieve.Slice trialDivisors layout 126 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_16384 : BitSieve.Slice trialDivisors layout 126 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_32768 : BitSieve.Slice trialDivisors layout 126 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_49152 : BitSieve.Slice trialDivisors layout 126 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_65536 : BitSieve.Slice trialDivisors layout 126 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_81920 : BitSieve.Slice trialDivisors layout 126 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_98304 : BitSieve.Slice trialDivisors layout 126 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_114688 : BitSieve.Slice trialDivisors layout 126 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_131072 : BitSieve.Slice trialDivisors layout 126 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_147456 : BitSieve.Slice trialDivisors layout 126 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_163840 : BitSieve.Slice trialDivisors layout 126 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_180224 : BitSieve.Slice trialDivisors layout 126 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_196608 : BitSieve.Slice trialDivisors layout 126 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_212992 : BitSieve.Slice trialDivisors layout 126 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_229376 : BitSieve.Slice trialDivisors layout 126 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_245760 : BitSieve.Slice trialDivisors layout 126 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_262144 : BitSieve.Slice trialDivisors layout 126 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_278528 : BitSieve.Slice trialDivisors layout 126 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_294912 : BitSieve.Slice trialDivisors layout 126 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_311296 : BitSieve.Slice trialDivisors layout 126 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_327680 : BitSieve.Slice trialDivisors layout 126 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_344064 : BitSieve.Slice trialDivisors layout 126 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_360448 : BitSieve.Slice trialDivisors layout 126 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_376832 : BitSieve.Slice trialDivisors layout 126 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_393216 : BitSieve.Slice trialDivisors layout 126 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_409600 : BitSieve.Slice trialDivisors layout 126 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_425984 : BitSieve.Slice trialDivisors layout 126 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_442368 : BitSieve.Slice trialDivisors layout 126 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_458752 : BitSieve.Slice trialDivisors layout 126 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_475136 : BitSieve.Slice trialDivisors layout 126 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_491520 : BitSieve.Slice trialDivisors layout 126 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice126_507904 : BitSieve.Slice trialDivisors layout 126 507904 3797 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask126 : layout.CheckedRange 126 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 511701) (by decide +kernel) (((((slice126_0.append slice126_16384).append (slice126_32768.append slice126_49152)).append ((slice126_65536.append slice126_81920).append (slice126_98304.append slice126_114688))).append (((slice126_131072.append slice126_147456).append (slice126_163840.append slice126_180224)).append ((slice126_196608.append slice126_212992).append (slice126_229376.append slice126_245760)))).append ((((slice126_262144.append slice126_278528).append (slice126_294912.append slice126_311296)).append ((slice126_327680.append slice126_344064).append (slice126_360448.append slice126_376832))).append (((slice126_393216.append slice126_409600).append (slice126_425984.append slice126_442368)).append ((slice126_458752.append slice126_475136).append (slice126_491520.append slice126_507904)))))

private theorem slice127_0 : BitSieve.Slice trialDivisors layout 127 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_16384 : BitSieve.Slice trialDivisors layout 127 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_32768 : BitSieve.Slice trialDivisors layout 127 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_49152 : BitSieve.Slice trialDivisors layout 127 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_65536 : BitSieve.Slice trialDivisors layout 127 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_81920 : BitSieve.Slice trialDivisors layout 127 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_98304 : BitSieve.Slice trialDivisors layout 127 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_114688 : BitSieve.Slice trialDivisors layout 127 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_131072 : BitSieve.Slice trialDivisors layout 127 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_147456 : BitSieve.Slice trialDivisors layout 127 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_163840 : BitSieve.Slice trialDivisors layout 127 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_180224 : BitSieve.Slice trialDivisors layout 127 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_196608 : BitSieve.Slice trialDivisors layout 127 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_212992 : BitSieve.Slice trialDivisors layout 127 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_229376 : BitSieve.Slice trialDivisors layout 127 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_245760 : BitSieve.Slice trialDivisors layout 127 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_262144 : BitSieve.Slice trialDivisors layout 127 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_278528 : BitSieve.Slice trialDivisors layout 127 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_294912 : BitSieve.Slice trialDivisors layout 127 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_311296 : BitSieve.Slice trialDivisors layout 127 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_327680 : BitSieve.Slice trialDivisors layout 127 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_344064 : BitSieve.Slice trialDivisors layout 127 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_360448 : BitSieve.Slice trialDivisors layout 127 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_376832 : BitSieve.Slice trialDivisors layout 127 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_393216 : BitSieve.Slice trialDivisors layout 127 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_409600 : BitSieve.Slice trialDivisors layout 127 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_425984 : BitSieve.Slice trialDivisors layout 127 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_442368 : BitSieve.Slice trialDivisors layout 127 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_458752 : BitSieve.Slice trialDivisors layout 127 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_475136 : BitSieve.Slice trialDivisors layout 127 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_491520 : BitSieve.Slice trialDivisors layout 127 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice127_507904 : BitSieve.Slice trialDivisors layout 127 507904 4309 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask127 : layout.CheckedRange 127 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 512213) (by decide +kernel) (((((slice127_0.append slice127_16384).append (slice127_32768.append slice127_49152)).append ((slice127_65536.append slice127_81920).append (slice127_98304.append slice127_114688))).append (((slice127_131072.append slice127_147456).append (slice127_163840.append slice127_180224)).append ((slice127_196608.append slice127_212992).append (slice127_229376.append slice127_245760)))).append ((((slice127_262144.append slice127_278528).append (slice127_294912.append slice127_311296)).append ((slice127_327680.append slice127_344064).append (slice127_360448.append slice127_376832))).append (((slice127_393216.append slice127_409600).append (slice127_425984.append slice127_442368)).append ((slice127_458752.append slice127_475136).append (slice127_491520.append slice127_507904)))))

theorem windowRange120 : layout.CheckedRange 120 8 :=
  (((mask120.append mask121).append (mask122.append mask123)).append ((mask124.append mask125).append (mask126.append mask127)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart29
