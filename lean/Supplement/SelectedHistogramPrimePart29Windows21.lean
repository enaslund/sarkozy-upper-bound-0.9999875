module

public import Supplement.SelectedHistogramPrimePart29Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart29

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice168_0 : BitSieve.Slice trialDivisors layout 168 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_16384 : BitSieve.Slice trialDivisors layout 168 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_32768 : BitSieve.Slice trialDivisors layout 168 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_49152 : BitSieve.Slice trialDivisors layout 168 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_65536 : BitSieve.Slice trialDivisors layout 168 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_81920 : BitSieve.Slice trialDivisors layout 168 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_98304 : BitSieve.Slice trialDivisors layout 168 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_114688 : BitSieve.Slice trialDivisors layout 168 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_131072 : BitSieve.Slice trialDivisors layout 168 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_147456 : BitSieve.Slice trialDivisors layout 168 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_163840 : BitSieve.Slice trialDivisors layout 168 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_180224 : BitSieve.Slice trialDivisors layout 168 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_196608 : BitSieve.Slice trialDivisors layout 168 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_212992 : BitSieve.Slice trialDivisors layout 168 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_229376 : BitSieve.Slice trialDivisors layout 168 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_245760 : BitSieve.Slice trialDivisors layout 168 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_262144 : BitSieve.Slice trialDivisors layout 168 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_278528 : BitSieve.Slice trialDivisors layout 168 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_294912 : BitSieve.Slice trialDivisors layout 168 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_311296 : BitSieve.Slice trialDivisors layout 168 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_327680 : BitSieve.Slice trialDivisors layout 168 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_344064 : BitSieve.Slice trialDivisors layout 168 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_360448 : BitSieve.Slice trialDivisors layout 168 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_376832 : BitSieve.Slice trialDivisors layout 168 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_393216 : BitSieve.Slice trialDivisors layout 168 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_409600 : BitSieve.Slice trialDivisors layout 168 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_425984 : BitSieve.Slice trialDivisors layout 168 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_442368 : BitSieve.Slice trialDivisors layout 168 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_458752 : BitSieve.Slice trialDivisors layout 168 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_475136 : BitSieve.Slice trialDivisors layout 168 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_491520 : BitSieve.Slice trialDivisors layout 168 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_507904 : BitSieve.Slice trialDivisors layout 168 507904 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice168_524288 : BitSieve.Slice trialDivisors layout 168 524288 9351 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask168 : layout.CheckedRange 168 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 533639) (by decide +kernel) (((((slice168_0.append slice168_16384).append (slice168_32768.append slice168_49152)).append ((slice168_65536.append slice168_81920).append (slice168_98304.append slice168_114688))).append (((slice168_131072.append slice168_147456).append (slice168_163840.append slice168_180224)).append ((slice168_196608.append slice168_212992).append (slice168_229376.append slice168_245760)))).append ((((slice168_262144.append slice168_278528).append (slice168_294912.append slice168_311296)).append ((slice168_327680.append slice168_344064).append (slice168_360448.append slice168_376832))).append (((slice168_393216.append slice168_409600).append (slice168_425984.append slice168_442368)).append ((slice168_458752.append slice168_475136).append (slice168_491520.append (slice168_507904.append slice168_524288))))))

private theorem slice169_0 : BitSieve.Slice trialDivisors layout 169 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_16384 : BitSieve.Slice trialDivisors layout 169 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_32768 : BitSieve.Slice trialDivisors layout 169 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_49152 : BitSieve.Slice trialDivisors layout 169 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_65536 : BitSieve.Slice trialDivisors layout 169 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_81920 : BitSieve.Slice trialDivisors layout 169 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_98304 : BitSieve.Slice trialDivisors layout 169 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_114688 : BitSieve.Slice trialDivisors layout 169 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_131072 : BitSieve.Slice trialDivisors layout 169 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_147456 : BitSieve.Slice trialDivisors layout 169 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_163840 : BitSieve.Slice trialDivisors layout 169 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_180224 : BitSieve.Slice trialDivisors layout 169 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_196608 : BitSieve.Slice trialDivisors layout 169 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_212992 : BitSieve.Slice trialDivisors layout 169 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_229376 : BitSieve.Slice trialDivisors layout 169 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_245760 : BitSieve.Slice trialDivisors layout 169 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_262144 : BitSieve.Slice trialDivisors layout 169 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_278528 : BitSieve.Slice trialDivisors layout 169 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_294912 : BitSieve.Slice trialDivisors layout 169 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_311296 : BitSieve.Slice trialDivisors layout 169 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_327680 : BitSieve.Slice trialDivisors layout 169 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_344064 : BitSieve.Slice trialDivisors layout 169 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_360448 : BitSieve.Slice trialDivisors layout 169 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_376832 : BitSieve.Slice trialDivisors layout 169 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_393216 : BitSieve.Slice trialDivisors layout 169 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_409600 : BitSieve.Slice trialDivisors layout 169 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_425984 : BitSieve.Slice trialDivisors layout 169 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_442368 : BitSieve.Slice trialDivisors layout 169 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_458752 : BitSieve.Slice trialDivisors layout 169 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_475136 : BitSieve.Slice trialDivisors layout 169 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_491520 : BitSieve.Slice trialDivisors layout 169 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_507904 : BitSieve.Slice trialDivisors layout 169 507904 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice169_524288 : BitSieve.Slice trialDivisors layout 169 524288 9885 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask169 : layout.CheckedRange 169 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 534173) (by decide +kernel) (((((slice169_0.append slice169_16384).append (slice169_32768.append slice169_49152)).append ((slice169_65536.append slice169_81920).append (slice169_98304.append slice169_114688))).append (((slice169_131072.append slice169_147456).append (slice169_163840.append slice169_180224)).append ((slice169_196608.append slice169_212992).append (slice169_229376.append slice169_245760)))).append ((((slice169_262144.append slice169_278528).append (slice169_294912.append slice169_311296)).append ((slice169_327680.append slice169_344064).append (slice169_360448.append slice169_376832))).append (((slice169_393216.append slice169_409600).append (slice169_425984.append slice169_442368)).append ((slice169_458752.append slice169_475136).append (slice169_491520.append (slice169_507904.append slice169_524288))))))

private theorem slice170_0 : BitSieve.Slice trialDivisors layout 170 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_16384 : BitSieve.Slice trialDivisors layout 170 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_32768 : BitSieve.Slice trialDivisors layout 170 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_49152 : BitSieve.Slice trialDivisors layout 170 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_65536 : BitSieve.Slice trialDivisors layout 170 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_81920 : BitSieve.Slice trialDivisors layout 170 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_98304 : BitSieve.Slice trialDivisors layout 170 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_114688 : BitSieve.Slice trialDivisors layout 170 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_131072 : BitSieve.Slice trialDivisors layout 170 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_147456 : BitSieve.Slice trialDivisors layout 170 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_163840 : BitSieve.Slice trialDivisors layout 170 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_180224 : BitSieve.Slice trialDivisors layout 170 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_196608 : BitSieve.Slice trialDivisors layout 170 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_212992 : BitSieve.Slice trialDivisors layout 170 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_229376 : BitSieve.Slice trialDivisors layout 170 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_245760 : BitSieve.Slice trialDivisors layout 170 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_262144 : BitSieve.Slice trialDivisors layout 170 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_278528 : BitSieve.Slice trialDivisors layout 170 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_294912 : BitSieve.Slice trialDivisors layout 170 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_311296 : BitSieve.Slice trialDivisors layout 170 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_327680 : BitSieve.Slice trialDivisors layout 170 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_344064 : BitSieve.Slice trialDivisors layout 170 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_360448 : BitSieve.Slice trialDivisors layout 170 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_376832 : BitSieve.Slice trialDivisors layout 170 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_393216 : BitSieve.Slice trialDivisors layout 170 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_409600 : BitSieve.Slice trialDivisors layout 170 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_425984 : BitSieve.Slice trialDivisors layout 170 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_442368 : BitSieve.Slice trialDivisors layout 170 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_458752 : BitSieve.Slice trialDivisors layout 170 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_475136 : BitSieve.Slice trialDivisors layout 170 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_491520 : BitSieve.Slice trialDivisors layout 170 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_507904 : BitSieve.Slice trialDivisors layout 170 507904 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice170_524288 : BitSieve.Slice trialDivisors layout 170 524288 10419 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask170 : layout.CheckedRange 170 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 534707) (by decide +kernel) (((((slice170_0.append slice170_16384).append (slice170_32768.append slice170_49152)).append ((slice170_65536.append slice170_81920).append (slice170_98304.append slice170_114688))).append (((slice170_131072.append slice170_147456).append (slice170_163840.append slice170_180224)).append ((slice170_196608.append slice170_212992).append (slice170_229376.append slice170_245760)))).append ((((slice170_262144.append slice170_278528).append (slice170_294912.append slice170_311296)).append ((slice170_327680.append slice170_344064).append (slice170_360448.append slice170_376832))).append (((slice170_393216.append slice170_409600).append (slice170_425984.append slice170_442368)).append ((slice170_458752.append slice170_475136).append (slice170_491520.append (slice170_507904.append slice170_524288))))))

private theorem slice171_0 : BitSieve.Slice trialDivisors layout 171 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_16384 : BitSieve.Slice trialDivisors layout 171 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_32768 : BitSieve.Slice trialDivisors layout 171 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_49152 : BitSieve.Slice trialDivisors layout 171 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_65536 : BitSieve.Slice trialDivisors layout 171 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_81920 : BitSieve.Slice trialDivisors layout 171 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_98304 : BitSieve.Slice trialDivisors layout 171 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_114688 : BitSieve.Slice trialDivisors layout 171 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_131072 : BitSieve.Slice trialDivisors layout 171 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_147456 : BitSieve.Slice trialDivisors layout 171 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_163840 : BitSieve.Slice trialDivisors layout 171 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_180224 : BitSieve.Slice trialDivisors layout 171 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_196608 : BitSieve.Slice trialDivisors layout 171 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_212992 : BitSieve.Slice trialDivisors layout 171 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_229376 : BitSieve.Slice trialDivisors layout 171 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_245760 : BitSieve.Slice trialDivisors layout 171 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_262144 : BitSieve.Slice trialDivisors layout 171 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_278528 : BitSieve.Slice trialDivisors layout 171 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_294912 : BitSieve.Slice trialDivisors layout 171 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_311296 : BitSieve.Slice trialDivisors layout 171 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_327680 : BitSieve.Slice trialDivisors layout 171 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_344064 : BitSieve.Slice trialDivisors layout 171 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_360448 : BitSieve.Slice trialDivisors layout 171 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_376832 : BitSieve.Slice trialDivisors layout 171 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_393216 : BitSieve.Slice trialDivisors layout 171 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_409600 : BitSieve.Slice trialDivisors layout 171 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_425984 : BitSieve.Slice trialDivisors layout 171 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_442368 : BitSieve.Slice trialDivisors layout 171 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_458752 : BitSieve.Slice trialDivisors layout 171 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_475136 : BitSieve.Slice trialDivisors layout 171 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_491520 : BitSieve.Slice trialDivisors layout 171 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_507904 : BitSieve.Slice trialDivisors layout 171 507904 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice171_524288 : BitSieve.Slice trialDivisors layout 171 524288 10954 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask171 : layout.CheckedRange 171 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 535242) (by decide +kernel) (((((slice171_0.append slice171_16384).append (slice171_32768.append slice171_49152)).append ((slice171_65536.append slice171_81920).append (slice171_98304.append slice171_114688))).append (((slice171_131072.append slice171_147456).append (slice171_163840.append slice171_180224)).append ((slice171_196608.append slice171_212992).append (slice171_229376.append slice171_245760)))).append ((((slice171_262144.append slice171_278528).append (slice171_294912.append slice171_311296)).append ((slice171_327680.append slice171_344064).append (slice171_360448.append slice171_376832))).append (((slice171_393216.append slice171_409600).append (slice171_425984.append slice171_442368)).append ((slice171_458752.append slice171_475136).append (slice171_491520.append (slice171_507904.append slice171_524288))))))

private theorem slice172_0 : BitSieve.Slice trialDivisors layout 172 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_16384 : BitSieve.Slice trialDivisors layout 172 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_32768 : BitSieve.Slice trialDivisors layout 172 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_49152 : BitSieve.Slice trialDivisors layout 172 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_65536 : BitSieve.Slice trialDivisors layout 172 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_81920 : BitSieve.Slice trialDivisors layout 172 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_98304 : BitSieve.Slice trialDivisors layout 172 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_114688 : BitSieve.Slice trialDivisors layout 172 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_131072 : BitSieve.Slice trialDivisors layout 172 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_147456 : BitSieve.Slice trialDivisors layout 172 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_163840 : BitSieve.Slice trialDivisors layout 172 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_180224 : BitSieve.Slice trialDivisors layout 172 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_196608 : BitSieve.Slice trialDivisors layout 172 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_212992 : BitSieve.Slice trialDivisors layout 172 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_229376 : BitSieve.Slice trialDivisors layout 172 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_245760 : BitSieve.Slice trialDivisors layout 172 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_262144 : BitSieve.Slice trialDivisors layout 172 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_278528 : BitSieve.Slice trialDivisors layout 172 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_294912 : BitSieve.Slice trialDivisors layout 172 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_311296 : BitSieve.Slice trialDivisors layout 172 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_327680 : BitSieve.Slice trialDivisors layout 172 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_344064 : BitSieve.Slice trialDivisors layout 172 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_360448 : BitSieve.Slice trialDivisors layout 172 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_376832 : BitSieve.Slice trialDivisors layout 172 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_393216 : BitSieve.Slice trialDivisors layout 172 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_409600 : BitSieve.Slice trialDivisors layout 172 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_425984 : BitSieve.Slice trialDivisors layout 172 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_442368 : BitSieve.Slice trialDivisors layout 172 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_458752 : BitSieve.Slice trialDivisors layout 172 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_475136 : BitSieve.Slice trialDivisors layout 172 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_491520 : BitSieve.Slice trialDivisors layout 172 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_507904 : BitSieve.Slice trialDivisors layout 172 507904 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice172_524288 : BitSieve.Slice trialDivisors layout 172 524288 11489 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask172 : layout.CheckedRange 172 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 535777) (by decide +kernel) (((((slice172_0.append slice172_16384).append (slice172_32768.append slice172_49152)).append ((slice172_65536.append slice172_81920).append (slice172_98304.append slice172_114688))).append (((slice172_131072.append slice172_147456).append (slice172_163840.append slice172_180224)).append ((slice172_196608.append slice172_212992).append (slice172_229376.append slice172_245760)))).append ((((slice172_262144.append slice172_278528).append (slice172_294912.append slice172_311296)).append ((slice172_327680.append slice172_344064).append (slice172_360448.append slice172_376832))).append (((slice172_393216.append slice172_409600).append (slice172_425984.append slice172_442368)).append ((slice172_458752.append slice172_475136).append (slice172_491520.append (slice172_507904.append slice172_524288))))))

private theorem slice173_0 : BitSieve.Slice trialDivisors layout 173 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_16384 : BitSieve.Slice trialDivisors layout 173 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_32768 : BitSieve.Slice trialDivisors layout 173 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_49152 : BitSieve.Slice trialDivisors layout 173 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_65536 : BitSieve.Slice trialDivisors layout 173 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_81920 : BitSieve.Slice trialDivisors layout 173 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_98304 : BitSieve.Slice trialDivisors layout 173 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_114688 : BitSieve.Slice trialDivisors layout 173 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_131072 : BitSieve.Slice trialDivisors layout 173 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_147456 : BitSieve.Slice trialDivisors layout 173 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_163840 : BitSieve.Slice trialDivisors layout 173 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_180224 : BitSieve.Slice trialDivisors layout 173 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_196608 : BitSieve.Slice trialDivisors layout 173 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_212992 : BitSieve.Slice trialDivisors layout 173 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_229376 : BitSieve.Slice trialDivisors layout 173 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_245760 : BitSieve.Slice trialDivisors layout 173 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_262144 : BitSieve.Slice trialDivisors layout 173 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_278528 : BitSieve.Slice trialDivisors layout 173 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_294912 : BitSieve.Slice trialDivisors layout 173 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_311296 : BitSieve.Slice trialDivisors layout 173 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_327680 : BitSieve.Slice trialDivisors layout 173 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_344064 : BitSieve.Slice trialDivisors layout 173 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_360448 : BitSieve.Slice trialDivisors layout 173 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_376832 : BitSieve.Slice trialDivisors layout 173 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_393216 : BitSieve.Slice trialDivisors layout 173 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_409600 : BitSieve.Slice trialDivisors layout 173 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_425984 : BitSieve.Slice trialDivisors layout 173 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_442368 : BitSieve.Slice trialDivisors layout 173 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_458752 : BitSieve.Slice trialDivisors layout 173 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_475136 : BitSieve.Slice trialDivisors layout 173 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_491520 : BitSieve.Slice trialDivisors layout 173 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_507904 : BitSieve.Slice trialDivisors layout 173 507904 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice173_524288 : BitSieve.Slice trialDivisors layout 173 524288 12025 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask173 : layout.CheckedRange 173 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 536313) (by decide +kernel) (((((slice173_0.append slice173_16384).append (slice173_32768.append slice173_49152)).append ((slice173_65536.append slice173_81920).append (slice173_98304.append slice173_114688))).append (((slice173_131072.append slice173_147456).append (slice173_163840.append slice173_180224)).append ((slice173_196608.append slice173_212992).append (slice173_229376.append slice173_245760)))).append ((((slice173_262144.append slice173_278528).append (slice173_294912.append slice173_311296)).append ((slice173_327680.append slice173_344064).append (slice173_360448.append slice173_376832))).append (((slice173_393216.append slice173_409600).append (slice173_425984.append slice173_442368)).append ((slice173_458752.append slice173_475136).append (slice173_491520.append (slice173_507904.append slice173_524288))))))

private theorem slice174_0 : BitSieve.Slice trialDivisors layout 174 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice174_16384 : BitSieve.Slice trialDivisors layout 174 16384 5687 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask174 : layout.CheckedRange 174 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 22071) (by decide +kernel) (slice174_0.append slice174_16384)

theorem windowRange168 : layout.CheckedRange 168 7 :=
  ((mask168.append (mask169.append mask170)).append ((mask171.append mask172).append (mask173.append mask174)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart29
