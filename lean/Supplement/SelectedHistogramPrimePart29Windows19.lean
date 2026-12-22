module

public import Supplement.SelectedHistogramPrimePart29Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart29

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice152_0 : BitSieve.Slice trialDivisors layout 152 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_16384 : BitSieve.Slice trialDivisors layout 152 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_32768 : BitSieve.Slice trialDivisors layout 152 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_49152 : BitSieve.Slice trialDivisors layout 152 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_65536 : BitSieve.Slice trialDivisors layout 152 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_81920 : BitSieve.Slice trialDivisors layout 152 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_98304 : BitSieve.Slice trialDivisors layout 152 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_114688 : BitSieve.Slice trialDivisors layout 152 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_131072 : BitSieve.Slice trialDivisors layout 152 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_147456 : BitSieve.Slice trialDivisors layout 152 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_163840 : BitSieve.Slice trialDivisors layout 152 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_180224 : BitSieve.Slice trialDivisors layout 152 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_196608 : BitSieve.Slice trialDivisors layout 152 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_212992 : BitSieve.Slice trialDivisors layout 152 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_229376 : BitSieve.Slice trialDivisors layout 152 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_245760 : BitSieve.Slice trialDivisors layout 152 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_262144 : BitSieve.Slice trialDivisors layout 152 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_278528 : BitSieve.Slice trialDivisors layout 152 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_294912 : BitSieve.Slice trialDivisors layout 152 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_311296 : BitSieve.Slice trialDivisors layout 152 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_327680 : BitSieve.Slice trialDivisors layout 152 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_344064 : BitSieve.Slice trialDivisors layout 152 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_360448 : BitSieve.Slice trialDivisors layout 152 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_376832 : BitSieve.Slice trialDivisors layout 152 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_393216 : BitSieve.Slice trialDivisors layout 152 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_409600 : BitSieve.Slice trialDivisors layout 152 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_425984 : BitSieve.Slice trialDivisors layout 152 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_442368 : BitSieve.Slice trialDivisors layout 152 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_458752 : BitSieve.Slice trialDivisors layout 152 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_475136 : BitSieve.Slice trialDivisors layout 152 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_491520 : BitSieve.Slice trialDivisors layout 152 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_507904 : BitSieve.Slice trialDivisors layout 152 507904 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice152_524288 : BitSieve.Slice trialDivisors layout 152 524288 885 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask152 : layout.CheckedRange 152 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 525173) (by decide +kernel) (((((slice152_0.append slice152_16384).append (slice152_32768.append slice152_49152)).append ((slice152_65536.append slice152_81920).append (slice152_98304.append slice152_114688))).append (((slice152_131072.append slice152_147456).append (slice152_163840.append slice152_180224)).append ((slice152_196608.append slice152_212992).append (slice152_229376.append slice152_245760)))).append ((((slice152_262144.append slice152_278528).append (slice152_294912.append slice152_311296)).append ((slice152_327680.append slice152_344064).append (slice152_360448.append slice152_376832))).append (((slice152_393216.append slice152_409600).append (slice152_425984.append slice152_442368)).append ((slice152_458752.append slice152_475136).append (slice152_491520.append (slice152_507904.append slice152_524288))))))

private theorem slice153_0 : BitSieve.Slice trialDivisors layout 153 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_16384 : BitSieve.Slice trialDivisors layout 153 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_32768 : BitSieve.Slice trialDivisors layout 153 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_49152 : BitSieve.Slice trialDivisors layout 153 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_65536 : BitSieve.Slice trialDivisors layout 153 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_81920 : BitSieve.Slice trialDivisors layout 153 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_98304 : BitSieve.Slice trialDivisors layout 153 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_114688 : BitSieve.Slice trialDivisors layout 153 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_131072 : BitSieve.Slice trialDivisors layout 153 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_147456 : BitSieve.Slice trialDivisors layout 153 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_163840 : BitSieve.Slice trialDivisors layout 153 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_180224 : BitSieve.Slice trialDivisors layout 153 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_196608 : BitSieve.Slice trialDivisors layout 153 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_212992 : BitSieve.Slice trialDivisors layout 153 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_229376 : BitSieve.Slice trialDivisors layout 153 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_245760 : BitSieve.Slice trialDivisors layout 153 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_262144 : BitSieve.Slice trialDivisors layout 153 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_278528 : BitSieve.Slice trialDivisors layout 153 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_294912 : BitSieve.Slice trialDivisors layout 153 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_311296 : BitSieve.Slice trialDivisors layout 153 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_327680 : BitSieve.Slice trialDivisors layout 153 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_344064 : BitSieve.Slice trialDivisors layout 153 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_360448 : BitSieve.Slice trialDivisors layout 153 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_376832 : BitSieve.Slice trialDivisors layout 153 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_393216 : BitSieve.Slice trialDivisors layout 153 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_409600 : BitSieve.Slice trialDivisors layout 153 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_425984 : BitSieve.Slice trialDivisors layout 153 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_442368 : BitSieve.Slice trialDivisors layout 153 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_458752 : BitSieve.Slice trialDivisors layout 153 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_475136 : BitSieve.Slice trialDivisors layout 153 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_491520 : BitSieve.Slice trialDivisors layout 153 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_507904 : BitSieve.Slice trialDivisors layout 153 507904 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice153_524288 : BitSieve.Slice trialDivisors layout 153 524288 1411 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask153 : layout.CheckedRange 153 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 525699) (by decide +kernel) (((((slice153_0.append slice153_16384).append (slice153_32768.append slice153_49152)).append ((slice153_65536.append slice153_81920).append (slice153_98304.append slice153_114688))).append (((slice153_131072.append slice153_147456).append (slice153_163840.append slice153_180224)).append ((slice153_196608.append slice153_212992).append (slice153_229376.append slice153_245760)))).append ((((slice153_262144.append slice153_278528).append (slice153_294912.append slice153_311296)).append ((slice153_327680.append slice153_344064).append (slice153_360448.append slice153_376832))).append (((slice153_393216.append slice153_409600).append (slice153_425984.append slice153_442368)).append ((slice153_458752.append slice153_475136).append (slice153_491520.append (slice153_507904.append slice153_524288))))))

private theorem slice154_0 : BitSieve.Slice trialDivisors layout 154 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_16384 : BitSieve.Slice trialDivisors layout 154 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_32768 : BitSieve.Slice trialDivisors layout 154 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_49152 : BitSieve.Slice trialDivisors layout 154 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_65536 : BitSieve.Slice trialDivisors layout 154 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_81920 : BitSieve.Slice trialDivisors layout 154 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_98304 : BitSieve.Slice trialDivisors layout 154 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_114688 : BitSieve.Slice trialDivisors layout 154 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_131072 : BitSieve.Slice trialDivisors layout 154 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_147456 : BitSieve.Slice trialDivisors layout 154 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_163840 : BitSieve.Slice trialDivisors layout 154 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_180224 : BitSieve.Slice trialDivisors layout 154 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_196608 : BitSieve.Slice trialDivisors layout 154 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_212992 : BitSieve.Slice trialDivisors layout 154 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_229376 : BitSieve.Slice trialDivisors layout 154 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_245760 : BitSieve.Slice trialDivisors layout 154 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_262144 : BitSieve.Slice trialDivisors layout 154 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_278528 : BitSieve.Slice trialDivisors layout 154 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_294912 : BitSieve.Slice trialDivisors layout 154 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_311296 : BitSieve.Slice trialDivisors layout 154 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_327680 : BitSieve.Slice trialDivisors layout 154 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_344064 : BitSieve.Slice trialDivisors layout 154 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_360448 : BitSieve.Slice trialDivisors layout 154 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_376832 : BitSieve.Slice trialDivisors layout 154 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_393216 : BitSieve.Slice trialDivisors layout 154 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_409600 : BitSieve.Slice trialDivisors layout 154 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_425984 : BitSieve.Slice trialDivisors layout 154 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_442368 : BitSieve.Slice trialDivisors layout 154 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_458752 : BitSieve.Slice trialDivisors layout 154 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_475136 : BitSieve.Slice trialDivisors layout 154 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_491520 : BitSieve.Slice trialDivisors layout 154 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_507904 : BitSieve.Slice trialDivisors layout 154 507904 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice154_524288 : BitSieve.Slice trialDivisors layout 154 524288 1936 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask154 : layout.CheckedRange 154 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 526224) (by decide +kernel) (((((slice154_0.append slice154_16384).append (slice154_32768.append slice154_49152)).append ((slice154_65536.append slice154_81920).append (slice154_98304.append slice154_114688))).append (((slice154_131072.append slice154_147456).append (slice154_163840.append slice154_180224)).append ((slice154_196608.append slice154_212992).append (slice154_229376.append slice154_245760)))).append ((((slice154_262144.append slice154_278528).append (slice154_294912.append slice154_311296)).append ((slice154_327680.append slice154_344064).append (slice154_360448.append slice154_376832))).append (((slice154_393216.append slice154_409600).append (slice154_425984.append slice154_442368)).append ((slice154_458752.append slice154_475136).append (slice154_491520.append (slice154_507904.append slice154_524288))))))

private theorem slice155_0 : BitSieve.Slice trialDivisors layout 155 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_16384 : BitSieve.Slice trialDivisors layout 155 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_32768 : BitSieve.Slice trialDivisors layout 155 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_49152 : BitSieve.Slice trialDivisors layout 155 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_65536 : BitSieve.Slice trialDivisors layout 155 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_81920 : BitSieve.Slice trialDivisors layout 155 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_98304 : BitSieve.Slice trialDivisors layout 155 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_114688 : BitSieve.Slice trialDivisors layout 155 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_131072 : BitSieve.Slice trialDivisors layout 155 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_147456 : BitSieve.Slice trialDivisors layout 155 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_163840 : BitSieve.Slice trialDivisors layout 155 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_180224 : BitSieve.Slice trialDivisors layout 155 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_196608 : BitSieve.Slice trialDivisors layout 155 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_212992 : BitSieve.Slice trialDivisors layout 155 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_229376 : BitSieve.Slice trialDivisors layout 155 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_245760 : BitSieve.Slice trialDivisors layout 155 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_262144 : BitSieve.Slice trialDivisors layout 155 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_278528 : BitSieve.Slice trialDivisors layout 155 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_294912 : BitSieve.Slice trialDivisors layout 155 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_311296 : BitSieve.Slice trialDivisors layout 155 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_327680 : BitSieve.Slice trialDivisors layout 155 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_344064 : BitSieve.Slice trialDivisors layout 155 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_360448 : BitSieve.Slice trialDivisors layout 155 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_376832 : BitSieve.Slice trialDivisors layout 155 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_393216 : BitSieve.Slice trialDivisors layout 155 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_409600 : BitSieve.Slice trialDivisors layout 155 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_425984 : BitSieve.Slice trialDivisors layout 155 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_442368 : BitSieve.Slice trialDivisors layout 155 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_458752 : BitSieve.Slice trialDivisors layout 155 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_475136 : BitSieve.Slice trialDivisors layout 155 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_491520 : BitSieve.Slice trialDivisors layout 155 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_507904 : BitSieve.Slice trialDivisors layout 155 507904 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice155_524288 : BitSieve.Slice trialDivisors layout 155 524288 2462 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask155 : layout.CheckedRange 155 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 526750) (by decide +kernel) (((((slice155_0.append slice155_16384).append (slice155_32768.append slice155_49152)).append ((slice155_65536.append slice155_81920).append (slice155_98304.append slice155_114688))).append (((slice155_131072.append slice155_147456).append (slice155_163840.append slice155_180224)).append ((slice155_196608.append slice155_212992).append (slice155_229376.append slice155_245760)))).append ((((slice155_262144.append slice155_278528).append (slice155_294912.append slice155_311296)).append ((slice155_327680.append slice155_344064).append (slice155_360448.append slice155_376832))).append (((slice155_393216.append slice155_409600).append (slice155_425984.append slice155_442368)).append ((slice155_458752.append slice155_475136).append (slice155_491520.append (slice155_507904.append slice155_524288))))))

private theorem slice156_0 : BitSieve.Slice trialDivisors layout 156 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_16384 : BitSieve.Slice trialDivisors layout 156 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_32768 : BitSieve.Slice trialDivisors layout 156 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_49152 : BitSieve.Slice trialDivisors layout 156 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_65536 : BitSieve.Slice trialDivisors layout 156 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_81920 : BitSieve.Slice trialDivisors layout 156 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_98304 : BitSieve.Slice trialDivisors layout 156 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_114688 : BitSieve.Slice trialDivisors layout 156 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_131072 : BitSieve.Slice trialDivisors layout 156 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_147456 : BitSieve.Slice trialDivisors layout 156 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_163840 : BitSieve.Slice trialDivisors layout 156 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_180224 : BitSieve.Slice trialDivisors layout 156 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_196608 : BitSieve.Slice trialDivisors layout 156 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_212992 : BitSieve.Slice trialDivisors layout 156 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_229376 : BitSieve.Slice trialDivisors layout 156 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_245760 : BitSieve.Slice trialDivisors layout 156 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_262144 : BitSieve.Slice trialDivisors layout 156 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_278528 : BitSieve.Slice trialDivisors layout 156 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_294912 : BitSieve.Slice trialDivisors layout 156 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_311296 : BitSieve.Slice trialDivisors layout 156 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_327680 : BitSieve.Slice trialDivisors layout 156 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_344064 : BitSieve.Slice trialDivisors layout 156 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_360448 : BitSieve.Slice trialDivisors layout 156 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_376832 : BitSieve.Slice trialDivisors layout 156 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_393216 : BitSieve.Slice trialDivisors layout 156 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_409600 : BitSieve.Slice trialDivisors layout 156 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_425984 : BitSieve.Slice trialDivisors layout 156 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_442368 : BitSieve.Slice trialDivisors layout 156 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_458752 : BitSieve.Slice trialDivisors layout 156 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_475136 : BitSieve.Slice trialDivisors layout 156 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_491520 : BitSieve.Slice trialDivisors layout 156 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_507904 : BitSieve.Slice trialDivisors layout 156 507904 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice156_524288 : BitSieve.Slice trialDivisors layout 156 524288 2989 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask156 : layout.CheckedRange 156 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 527277) (by decide +kernel) (((((slice156_0.append slice156_16384).append (slice156_32768.append slice156_49152)).append ((slice156_65536.append slice156_81920).append (slice156_98304.append slice156_114688))).append (((slice156_131072.append slice156_147456).append (slice156_163840.append slice156_180224)).append ((slice156_196608.append slice156_212992).append (slice156_229376.append slice156_245760)))).append ((((slice156_262144.append slice156_278528).append (slice156_294912.append slice156_311296)).append ((slice156_327680.append slice156_344064).append (slice156_360448.append slice156_376832))).append (((slice156_393216.append slice156_409600).append (slice156_425984.append slice156_442368)).append ((slice156_458752.append slice156_475136).append (slice156_491520.append (slice156_507904.append slice156_524288))))))

private theorem slice157_0 : BitSieve.Slice trialDivisors layout 157 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_16384 : BitSieve.Slice trialDivisors layout 157 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_32768 : BitSieve.Slice trialDivisors layout 157 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_49152 : BitSieve.Slice trialDivisors layout 157 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_65536 : BitSieve.Slice trialDivisors layout 157 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_81920 : BitSieve.Slice trialDivisors layout 157 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_98304 : BitSieve.Slice trialDivisors layout 157 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_114688 : BitSieve.Slice trialDivisors layout 157 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_131072 : BitSieve.Slice trialDivisors layout 157 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_147456 : BitSieve.Slice trialDivisors layout 157 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_163840 : BitSieve.Slice trialDivisors layout 157 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_180224 : BitSieve.Slice trialDivisors layout 157 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_196608 : BitSieve.Slice trialDivisors layout 157 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_212992 : BitSieve.Slice trialDivisors layout 157 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_229376 : BitSieve.Slice trialDivisors layout 157 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_245760 : BitSieve.Slice trialDivisors layout 157 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_262144 : BitSieve.Slice trialDivisors layout 157 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_278528 : BitSieve.Slice trialDivisors layout 157 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_294912 : BitSieve.Slice trialDivisors layout 157 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_311296 : BitSieve.Slice trialDivisors layout 157 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_327680 : BitSieve.Slice trialDivisors layout 157 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_344064 : BitSieve.Slice trialDivisors layout 157 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_360448 : BitSieve.Slice trialDivisors layout 157 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_376832 : BitSieve.Slice trialDivisors layout 157 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_393216 : BitSieve.Slice trialDivisors layout 157 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_409600 : BitSieve.Slice trialDivisors layout 157 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_425984 : BitSieve.Slice trialDivisors layout 157 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_442368 : BitSieve.Slice trialDivisors layout 157 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_458752 : BitSieve.Slice trialDivisors layout 157 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_475136 : BitSieve.Slice trialDivisors layout 157 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_491520 : BitSieve.Slice trialDivisors layout 157 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_507904 : BitSieve.Slice trialDivisors layout 157 507904 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice157_524288 : BitSieve.Slice trialDivisors layout 157 524288 3516 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask157 : layout.CheckedRange 157 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 527804) (by decide +kernel) (((((slice157_0.append slice157_16384).append (slice157_32768.append slice157_49152)).append ((slice157_65536.append slice157_81920).append (slice157_98304.append slice157_114688))).append (((slice157_131072.append slice157_147456).append (slice157_163840.append slice157_180224)).append ((slice157_196608.append slice157_212992).append (slice157_229376.append slice157_245760)))).append ((((slice157_262144.append slice157_278528).append (slice157_294912.append slice157_311296)).append ((slice157_327680.append slice157_344064).append (slice157_360448.append slice157_376832))).append (((slice157_393216.append slice157_409600).append (slice157_425984.append slice157_442368)).append ((slice157_458752.append slice157_475136).append (slice157_491520.append (slice157_507904.append slice157_524288))))))

private theorem slice158_0 : BitSieve.Slice trialDivisors layout 158 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_16384 : BitSieve.Slice trialDivisors layout 158 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_32768 : BitSieve.Slice trialDivisors layout 158 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_49152 : BitSieve.Slice trialDivisors layout 158 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_65536 : BitSieve.Slice trialDivisors layout 158 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_81920 : BitSieve.Slice trialDivisors layout 158 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_98304 : BitSieve.Slice trialDivisors layout 158 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_114688 : BitSieve.Slice trialDivisors layout 158 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_131072 : BitSieve.Slice trialDivisors layout 158 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_147456 : BitSieve.Slice trialDivisors layout 158 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_163840 : BitSieve.Slice trialDivisors layout 158 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_180224 : BitSieve.Slice trialDivisors layout 158 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_196608 : BitSieve.Slice trialDivisors layout 158 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_212992 : BitSieve.Slice trialDivisors layout 158 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_229376 : BitSieve.Slice trialDivisors layout 158 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_245760 : BitSieve.Slice trialDivisors layout 158 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_262144 : BitSieve.Slice trialDivisors layout 158 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_278528 : BitSieve.Slice trialDivisors layout 158 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_294912 : BitSieve.Slice trialDivisors layout 158 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_311296 : BitSieve.Slice trialDivisors layout 158 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_327680 : BitSieve.Slice trialDivisors layout 158 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_344064 : BitSieve.Slice trialDivisors layout 158 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_360448 : BitSieve.Slice trialDivisors layout 158 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_376832 : BitSieve.Slice trialDivisors layout 158 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_393216 : BitSieve.Slice trialDivisors layout 158 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_409600 : BitSieve.Slice trialDivisors layout 158 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_425984 : BitSieve.Slice trialDivisors layout 158 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_442368 : BitSieve.Slice trialDivisors layout 158 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_458752 : BitSieve.Slice trialDivisors layout 158 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_475136 : BitSieve.Slice trialDivisors layout 158 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_491520 : BitSieve.Slice trialDivisors layout 158 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_507904 : BitSieve.Slice trialDivisors layout 158 507904 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice158_524288 : BitSieve.Slice trialDivisors layout 158 524288 4044 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask158 : layout.CheckedRange 158 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 528332) (by decide +kernel) (((((slice158_0.append slice158_16384).append (slice158_32768.append slice158_49152)).append ((slice158_65536.append slice158_81920).append (slice158_98304.append slice158_114688))).append (((slice158_131072.append slice158_147456).append (slice158_163840.append slice158_180224)).append ((slice158_196608.append slice158_212992).append (slice158_229376.append slice158_245760)))).append ((((slice158_262144.append slice158_278528).append (slice158_294912.append slice158_311296)).append ((slice158_327680.append slice158_344064).append (slice158_360448.append slice158_376832))).append (((slice158_393216.append slice158_409600).append (slice158_425984.append slice158_442368)).append ((slice158_458752.append slice158_475136).append (slice158_491520.append (slice158_507904.append slice158_524288))))))

private theorem slice159_0 : BitSieve.Slice trialDivisors layout 159 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_16384 : BitSieve.Slice trialDivisors layout 159 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_32768 : BitSieve.Slice trialDivisors layout 159 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_49152 : BitSieve.Slice trialDivisors layout 159 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_65536 : BitSieve.Slice trialDivisors layout 159 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_81920 : BitSieve.Slice trialDivisors layout 159 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_98304 : BitSieve.Slice trialDivisors layout 159 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_114688 : BitSieve.Slice trialDivisors layout 159 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_131072 : BitSieve.Slice trialDivisors layout 159 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_147456 : BitSieve.Slice trialDivisors layout 159 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_163840 : BitSieve.Slice trialDivisors layout 159 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_180224 : BitSieve.Slice trialDivisors layout 159 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_196608 : BitSieve.Slice trialDivisors layout 159 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_212992 : BitSieve.Slice trialDivisors layout 159 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_229376 : BitSieve.Slice trialDivisors layout 159 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_245760 : BitSieve.Slice trialDivisors layout 159 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_262144 : BitSieve.Slice trialDivisors layout 159 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_278528 : BitSieve.Slice trialDivisors layout 159 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_294912 : BitSieve.Slice trialDivisors layout 159 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_311296 : BitSieve.Slice trialDivisors layout 159 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_327680 : BitSieve.Slice trialDivisors layout 159 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_344064 : BitSieve.Slice trialDivisors layout 159 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_360448 : BitSieve.Slice trialDivisors layout 159 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_376832 : BitSieve.Slice trialDivisors layout 159 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_393216 : BitSieve.Slice trialDivisors layout 159 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_409600 : BitSieve.Slice trialDivisors layout 159 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_425984 : BitSieve.Slice trialDivisors layout 159 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_442368 : BitSieve.Slice trialDivisors layout 159 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_458752 : BitSieve.Slice trialDivisors layout 159 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_475136 : BitSieve.Slice trialDivisors layout 159 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_491520 : BitSieve.Slice trialDivisors layout 159 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_507904 : BitSieve.Slice trialDivisors layout 159 507904 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice159_524288 : BitSieve.Slice trialDivisors layout 159 524288 4573 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask159 : layout.CheckedRange 159 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 528861) (by decide +kernel) (((((slice159_0.append slice159_16384).append (slice159_32768.append slice159_49152)).append ((slice159_65536.append slice159_81920).append (slice159_98304.append slice159_114688))).append (((slice159_131072.append slice159_147456).append (slice159_163840.append slice159_180224)).append ((slice159_196608.append slice159_212992).append (slice159_229376.append slice159_245760)))).append ((((slice159_262144.append slice159_278528).append (slice159_294912.append slice159_311296)).append ((slice159_327680.append slice159_344064).append (slice159_360448.append slice159_376832))).append (((slice159_393216.append slice159_409600).append (slice159_425984.append slice159_442368)).append ((slice159_458752.append slice159_475136).append (slice159_491520.append (slice159_507904.append slice159_524288))))))

theorem windowRange152 : layout.CheckedRange 152 8 :=
  (((mask152.append mask153).append (mask154.append mask155)).append ((mask156.append mask157).append (mask158.append mask159)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart29
