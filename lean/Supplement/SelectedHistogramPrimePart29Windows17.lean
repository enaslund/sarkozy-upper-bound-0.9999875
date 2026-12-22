module

public import Supplement.SelectedHistogramPrimePart29Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart29

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice136_0 : BitSieve.Slice trialDivisors layout 136 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_16384 : BitSieve.Slice trialDivisors layout 136 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_32768 : BitSieve.Slice trialDivisors layout 136 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_49152 : BitSieve.Slice trialDivisors layout 136 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_65536 : BitSieve.Slice trialDivisors layout 136 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_81920 : BitSieve.Slice trialDivisors layout 136 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_98304 : BitSieve.Slice trialDivisors layout 136 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_114688 : BitSieve.Slice trialDivisors layout 136 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_131072 : BitSieve.Slice trialDivisors layout 136 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_147456 : BitSieve.Slice trialDivisors layout 136 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_163840 : BitSieve.Slice trialDivisors layout 136 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_180224 : BitSieve.Slice trialDivisors layout 136 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_196608 : BitSieve.Slice trialDivisors layout 136 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_212992 : BitSieve.Slice trialDivisors layout 136 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_229376 : BitSieve.Slice trialDivisors layout 136 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_245760 : BitSieve.Slice trialDivisors layout 136 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_262144 : BitSieve.Slice trialDivisors layout 136 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_278528 : BitSieve.Slice trialDivisors layout 136 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_294912 : BitSieve.Slice trialDivisors layout 136 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_311296 : BitSieve.Slice trialDivisors layout 136 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_327680 : BitSieve.Slice trialDivisors layout 136 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_344064 : BitSieve.Slice trialDivisors layout 136 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_360448 : BitSieve.Slice trialDivisors layout 136 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_376832 : BitSieve.Slice trialDivisors layout 136 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_393216 : BitSieve.Slice trialDivisors layout 136 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_409600 : BitSieve.Slice trialDivisors layout 136 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_425984 : BitSieve.Slice trialDivisors layout 136 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_442368 : BitSieve.Slice trialDivisors layout 136 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_458752 : BitSieve.Slice trialDivisors layout 136 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_475136 : BitSieve.Slice trialDivisors layout 136 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_491520 : BitSieve.Slice trialDivisors layout 136 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice136_507904 : BitSieve.Slice trialDivisors layout 136 507904 8938 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask136 : layout.CheckedRange 136 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 516842) (by decide +kernel) (((((slice136_0.append slice136_16384).append (slice136_32768.append slice136_49152)).append ((slice136_65536.append slice136_81920).append (slice136_98304.append slice136_114688))).append (((slice136_131072.append slice136_147456).append (slice136_163840.append slice136_180224)).append ((slice136_196608.append slice136_212992).append (slice136_229376.append slice136_245760)))).append ((((slice136_262144.append slice136_278528).append (slice136_294912.append slice136_311296)).append ((slice136_327680.append slice136_344064).append (slice136_360448.append slice136_376832))).append (((slice136_393216.append slice136_409600).append (slice136_425984.append slice136_442368)).append ((slice136_458752.append slice136_475136).append (slice136_491520.append slice136_507904)))))

private theorem slice137_0 : BitSieve.Slice trialDivisors layout 137 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_16384 : BitSieve.Slice trialDivisors layout 137 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_32768 : BitSieve.Slice trialDivisors layout 137 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_49152 : BitSieve.Slice trialDivisors layout 137 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_65536 : BitSieve.Slice trialDivisors layout 137 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_81920 : BitSieve.Slice trialDivisors layout 137 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_98304 : BitSieve.Slice trialDivisors layout 137 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_114688 : BitSieve.Slice trialDivisors layout 137 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_131072 : BitSieve.Slice trialDivisors layout 137 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_147456 : BitSieve.Slice trialDivisors layout 137 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_163840 : BitSieve.Slice trialDivisors layout 137 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_180224 : BitSieve.Slice trialDivisors layout 137 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_196608 : BitSieve.Slice trialDivisors layout 137 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_212992 : BitSieve.Slice trialDivisors layout 137 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_229376 : BitSieve.Slice trialDivisors layout 137 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_245760 : BitSieve.Slice trialDivisors layout 137 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_262144 : BitSieve.Slice trialDivisors layout 137 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_278528 : BitSieve.Slice trialDivisors layout 137 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_294912 : BitSieve.Slice trialDivisors layout 137 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_311296 : BitSieve.Slice trialDivisors layout 137 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_327680 : BitSieve.Slice trialDivisors layout 137 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_344064 : BitSieve.Slice trialDivisors layout 137 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_360448 : BitSieve.Slice trialDivisors layout 137 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_376832 : BitSieve.Slice trialDivisors layout 137 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_393216 : BitSieve.Slice trialDivisors layout 137 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_409600 : BitSieve.Slice trialDivisors layout 137 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_425984 : BitSieve.Slice trialDivisors layout 137 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_442368 : BitSieve.Slice trialDivisors layout 137 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_458752 : BitSieve.Slice trialDivisors layout 137 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_475136 : BitSieve.Slice trialDivisors layout 137 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_491520 : BitSieve.Slice trialDivisors layout 137 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice137_507904 : BitSieve.Slice trialDivisors layout 137 507904 9454 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask137 : layout.CheckedRange 137 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 517358) (by decide +kernel) (((((slice137_0.append slice137_16384).append (slice137_32768.append slice137_49152)).append ((slice137_65536.append slice137_81920).append (slice137_98304.append slice137_114688))).append (((slice137_131072.append slice137_147456).append (slice137_163840.append slice137_180224)).append ((slice137_196608.append slice137_212992).append (slice137_229376.append slice137_245760)))).append ((((slice137_262144.append slice137_278528).append (slice137_294912.append slice137_311296)).append ((slice137_327680.append slice137_344064).append (slice137_360448.append slice137_376832))).append (((slice137_393216.append slice137_409600).append (slice137_425984.append slice137_442368)).append ((slice137_458752.append slice137_475136).append (slice137_491520.append slice137_507904)))))

private theorem slice138_0 : BitSieve.Slice trialDivisors layout 138 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_16384 : BitSieve.Slice trialDivisors layout 138 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_32768 : BitSieve.Slice trialDivisors layout 138 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_49152 : BitSieve.Slice trialDivisors layout 138 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_65536 : BitSieve.Slice trialDivisors layout 138 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_81920 : BitSieve.Slice trialDivisors layout 138 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_98304 : BitSieve.Slice trialDivisors layout 138 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_114688 : BitSieve.Slice trialDivisors layout 138 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_131072 : BitSieve.Slice trialDivisors layout 138 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_147456 : BitSieve.Slice trialDivisors layout 138 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_163840 : BitSieve.Slice trialDivisors layout 138 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_180224 : BitSieve.Slice trialDivisors layout 138 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_196608 : BitSieve.Slice trialDivisors layout 138 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_212992 : BitSieve.Slice trialDivisors layout 138 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_229376 : BitSieve.Slice trialDivisors layout 138 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_245760 : BitSieve.Slice trialDivisors layout 138 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_262144 : BitSieve.Slice trialDivisors layout 138 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_278528 : BitSieve.Slice trialDivisors layout 138 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_294912 : BitSieve.Slice trialDivisors layout 138 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_311296 : BitSieve.Slice trialDivisors layout 138 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_327680 : BitSieve.Slice trialDivisors layout 138 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_344064 : BitSieve.Slice trialDivisors layout 138 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_360448 : BitSieve.Slice trialDivisors layout 138 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_376832 : BitSieve.Slice trialDivisors layout 138 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_393216 : BitSieve.Slice trialDivisors layout 138 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_409600 : BitSieve.Slice trialDivisors layout 138 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_425984 : BitSieve.Slice trialDivisors layout 138 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_442368 : BitSieve.Slice trialDivisors layout 138 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_458752 : BitSieve.Slice trialDivisors layout 138 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_475136 : BitSieve.Slice trialDivisors layout 138 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_491520 : BitSieve.Slice trialDivisors layout 138 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice138_507904 : BitSieve.Slice trialDivisors layout 138 507904 9971 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask138 : layout.CheckedRange 138 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 517875) (by decide +kernel) (((((slice138_0.append slice138_16384).append (slice138_32768.append slice138_49152)).append ((slice138_65536.append slice138_81920).append (slice138_98304.append slice138_114688))).append (((slice138_131072.append slice138_147456).append (slice138_163840.append slice138_180224)).append ((slice138_196608.append slice138_212992).append (slice138_229376.append slice138_245760)))).append ((((slice138_262144.append slice138_278528).append (slice138_294912.append slice138_311296)).append ((slice138_327680.append slice138_344064).append (slice138_360448.append slice138_376832))).append (((slice138_393216.append slice138_409600).append (slice138_425984.append slice138_442368)).append ((slice138_458752.append slice138_475136).append (slice138_491520.append slice138_507904)))))

private theorem slice139_0 : BitSieve.Slice trialDivisors layout 139 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_16384 : BitSieve.Slice trialDivisors layout 139 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_32768 : BitSieve.Slice trialDivisors layout 139 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_49152 : BitSieve.Slice trialDivisors layout 139 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_65536 : BitSieve.Slice trialDivisors layout 139 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_81920 : BitSieve.Slice trialDivisors layout 139 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_98304 : BitSieve.Slice trialDivisors layout 139 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_114688 : BitSieve.Slice trialDivisors layout 139 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_131072 : BitSieve.Slice trialDivisors layout 139 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_147456 : BitSieve.Slice trialDivisors layout 139 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_163840 : BitSieve.Slice trialDivisors layout 139 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_180224 : BitSieve.Slice trialDivisors layout 139 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_196608 : BitSieve.Slice trialDivisors layout 139 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_212992 : BitSieve.Slice trialDivisors layout 139 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_229376 : BitSieve.Slice trialDivisors layout 139 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_245760 : BitSieve.Slice trialDivisors layout 139 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_262144 : BitSieve.Slice trialDivisors layout 139 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_278528 : BitSieve.Slice trialDivisors layout 139 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_294912 : BitSieve.Slice trialDivisors layout 139 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_311296 : BitSieve.Slice trialDivisors layout 139 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_327680 : BitSieve.Slice trialDivisors layout 139 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_344064 : BitSieve.Slice trialDivisors layout 139 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_360448 : BitSieve.Slice trialDivisors layout 139 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_376832 : BitSieve.Slice trialDivisors layout 139 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_393216 : BitSieve.Slice trialDivisors layout 139 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_409600 : BitSieve.Slice trialDivisors layout 139 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_425984 : BitSieve.Slice trialDivisors layout 139 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_442368 : BitSieve.Slice trialDivisors layout 139 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_458752 : BitSieve.Slice trialDivisors layout 139 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_475136 : BitSieve.Slice trialDivisors layout 139 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_491520 : BitSieve.Slice trialDivisors layout 139 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice139_507904 : BitSieve.Slice trialDivisors layout 139 507904 10490 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask139 : layout.CheckedRange 139 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 518394) (by decide +kernel) (((((slice139_0.append slice139_16384).append (slice139_32768.append slice139_49152)).append ((slice139_65536.append slice139_81920).append (slice139_98304.append slice139_114688))).append (((slice139_131072.append slice139_147456).append (slice139_163840.append slice139_180224)).append ((slice139_196608.append slice139_212992).append (slice139_229376.append slice139_245760)))).append ((((slice139_262144.append slice139_278528).append (slice139_294912.append slice139_311296)).append ((slice139_327680.append slice139_344064).append (slice139_360448.append slice139_376832))).append (((slice139_393216.append slice139_409600).append (slice139_425984.append slice139_442368)).append ((slice139_458752.append slice139_475136).append (slice139_491520.append slice139_507904)))))

private theorem slice140_0 : BitSieve.Slice trialDivisors layout 140 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_16384 : BitSieve.Slice trialDivisors layout 140 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_32768 : BitSieve.Slice trialDivisors layout 140 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_49152 : BitSieve.Slice trialDivisors layout 140 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_65536 : BitSieve.Slice trialDivisors layout 140 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_81920 : BitSieve.Slice trialDivisors layout 140 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_98304 : BitSieve.Slice trialDivisors layout 140 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_114688 : BitSieve.Slice trialDivisors layout 140 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_131072 : BitSieve.Slice trialDivisors layout 140 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_147456 : BitSieve.Slice trialDivisors layout 140 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_163840 : BitSieve.Slice trialDivisors layout 140 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_180224 : BitSieve.Slice trialDivisors layout 140 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_196608 : BitSieve.Slice trialDivisors layout 140 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_212992 : BitSieve.Slice trialDivisors layout 140 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_229376 : BitSieve.Slice trialDivisors layout 140 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_245760 : BitSieve.Slice trialDivisors layout 140 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_262144 : BitSieve.Slice trialDivisors layout 140 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_278528 : BitSieve.Slice trialDivisors layout 140 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_294912 : BitSieve.Slice trialDivisors layout 140 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_311296 : BitSieve.Slice trialDivisors layout 140 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_327680 : BitSieve.Slice trialDivisors layout 140 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_344064 : BitSieve.Slice trialDivisors layout 140 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_360448 : BitSieve.Slice trialDivisors layout 140 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_376832 : BitSieve.Slice trialDivisors layout 140 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_393216 : BitSieve.Slice trialDivisors layout 140 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_409600 : BitSieve.Slice trialDivisors layout 140 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_425984 : BitSieve.Slice trialDivisors layout 140 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_442368 : BitSieve.Slice trialDivisors layout 140 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_458752 : BitSieve.Slice trialDivisors layout 140 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_475136 : BitSieve.Slice trialDivisors layout 140 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_491520 : BitSieve.Slice trialDivisors layout 140 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice140_507904 : BitSieve.Slice trialDivisors layout 140 507904 11008 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask140 : layout.CheckedRange 140 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 518912) (by decide +kernel) (((((slice140_0.append slice140_16384).append (slice140_32768.append slice140_49152)).append ((slice140_65536.append slice140_81920).append (slice140_98304.append slice140_114688))).append (((slice140_131072.append slice140_147456).append (slice140_163840.append slice140_180224)).append ((slice140_196608.append slice140_212992).append (slice140_229376.append slice140_245760)))).append ((((slice140_262144.append slice140_278528).append (slice140_294912.append slice140_311296)).append ((slice140_327680.append slice140_344064).append (slice140_360448.append slice140_376832))).append (((slice140_393216.append slice140_409600).append (slice140_425984.append slice140_442368)).append ((slice140_458752.append slice140_475136).append (slice140_491520.append slice140_507904)))))

private theorem slice141_0 : BitSieve.Slice trialDivisors layout 141 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_16384 : BitSieve.Slice trialDivisors layout 141 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_32768 : BitSieve.Slice trialDivisors layout 141 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_49152 : BitSieve.Slice trialDivisors layout 141 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_65536 : BitSieve.Slice trialDivisors layout 141 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_81920 : BitSieve.Slice trialDivisors layout 141 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_98304 : BitSieve.Slice trialDivisors layout 141 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_114688 : BitSieve.Slice trialDivisors layout 141 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_131072 : BitSieve.Slice trialDivisors layout 141 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_147456 : BitSieve.Slice trialDivisors layout 141 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_163840 : BitSieve.Slice trialDivisors layout 141 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_180224 : BitSieve.Slice trialDivisors layout 141 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_196608 : BitSieve.Slice trialDivisors layout 141 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_212992 : BitSieve.Slice trialDivisors layout 141 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_229376 : BitSieve.Slice trialDivisors layout 141 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_245760 : BitSieve.Slice trialDivisors layout 141 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_262144 : BitSieve.Slice trialDivisors layout 141 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_278528 : BitSieve.Slice trialDivisors layout 141 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_294912 : BitSieve.Slice trialDivisors layout 141 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_311296 : BitSieve.Slice trialDivisors layout 141 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_327680 : BitSieve.Slice trialDivisors layout 141 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_344064 : BitSieve.Slice trialDivisors layout 141 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_360448 : BitSieve.Slice trialDivisors layout 141 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_376832 : BitSieve.Slice trialDivisors layout 141 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_393216 : BitSieve.Slice trialDivisors layout 141 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_409600 : BitSieve.Slice trialDivisors layout 141 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_425984 : BitSieve.Slice trialDivisors layout 141 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_442368 : BitSieve.Slice trialDivisors layout 141 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_458752 : BitSieve.Slice trialDivisors layout 141 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_475136 : BitSieve.Slice trialDivisors layout 141 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_491520 : BitSieve.Slice trialDivisors layout 141 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice141_507904 : BitSieve.Slice trialDivisors layout 141 507904 11527 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask141 : layout.CheckedRange 141 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 519431) (by decide +kernel) (((((slice141_0.append slice141_16384).append (slice141_32768.append slice141_49152)).append ((slice141_65536.append slice141_81920).append (slice141_98304.append slice141_114688))).append (((slice141_131072.append slice141_147456).append (slice141_163840.append slice141_180224)).append ((slice141_196608.append slice141_212992).append (slice141_229376.append slice141_245760)))).append ((((slice141_262144.append slice141_278528).append (slice141_294912.append slice141_311296)).append ((slice141_327680.append slice141_344064).append (slice141_360448.append slice141_376832))).append (((slice141_393216.append slice141_409600).append (slice141_425984.append slice141_442368)).append ((slice141_458752.append slice141_475136).append (slice141_491520.append slice141_507904)))))

private theorem slice142_0 : BitSieve.Slice trialDivisors layout 142 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_16384 : BitSieve.Slice trialDivisors layout 142 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_32768 : BitSieve.Slice trialDivisors layout 142 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_49152 : BitSieve.Slice trialDivisors layout 142 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_65536 : BitSieve.Slice trialDivisors layout 142 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_81920 : BitSieve.Slice trialDivisors layout 142 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_98304 : BitSieve.Slice trialDivisors layout 142 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_114688 : BitSieve.Slice trialDivisors layout 142 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_131072 : BitSieve.Slice trialDivisors layout 142 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_147456 : BitSieve.Slice trialDivisors layout 142 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_163840 : BitSieve.Slice trialDivisors layout 142 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_180224 : BitSieve.Slice trialDivisors layout 142 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_196608 : BitSieve.Slice trialDivisors layout 142 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_212992 : BitSieve.Slice trialDivisors layout 142 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_229376 : BitSieve.Slice trialDivisors layout 142 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_245760 : BitSieve.Slice trialDivisors layout 142 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_262144 : BitSieve.Slice trialDivisors layout 142 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_278528 : BitSieve.Slice trialDivisors layout 142 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_294912 : BitSieve.Slice trialDivisors layout 142 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_311296 : BitSieve.Slice trialDivisors layout 142 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_327680 : BitSieve.Slice trialDivisors layout 142 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_344064 : BitSieve.Slice trialDivisors layout 142 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_360448 : BitSieve.Slice trialDivisors layout 142 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_376832 : BitSieve.Slice trialDivisors layout 142 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_393216 : BitSieve.Slice trialDivisors layout 142 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_409600 : BitSieve.Slice trialDivisors layout 142 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_425984 : BitSieve.Slice trialDivisors layout 142 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_442368 : BitSieve.Slice trialDivisors layout 142 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_458752 : BitSieve.Slice trialDivisors layout 142 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_475136 : BitSieve.Slice trialDivisors layout 142 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_491520 : BitSieve.Slice trialDivisors layout 142 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice142_507904 : BitSieve.Slice trialDivisors layout 142 507904 12046 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask142 : layout.CheckedRange 142 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 519950) (by decide +kernel) (((((slice142_0.append slice142_16384).append (slice142_32768.append slice142_49152)).append ((slice142_65536.append slice142_81920).append (slice142_98304.append slice142_114688))).append (((slice142_131072.append slice142_147456).append (slice142_163840.append slice142_180224)).append ((slice142_196608.append slice142_212992).append (slice142_229376.append slice142_245760)))).append ((((slice142_262144.append slice142_278528).append (slice142_294912.append slice142_311296)).append ((slice142_327680.append slice142_344064).append (slice142_360448.append slice142_376832))).append (((slice142_393216.append slice142_409600).append (slice142_425984.append slice142_442368)).append ((slice142_458752.append slice142_475136).append (slice142_491520.append slice142_507904)))))

private theorem slice143_0 : BitSieve.Slice trialDivisors layout 143 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_16384 : BitSieve.Slice trialDivisors layout 143 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_32768 : BitSieve.Slice trialDivisors layout 143 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_49152 : BitSieve.Slice trialDivisors layout 143 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_65536 : BitSieve.Slice trialDivisors layout 143 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_81920 : BitSieve.Slice trialDivisors layout 143 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_98304 : BitSieve.Slice trialDivisors layout 143 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_114688 : BitSieve.Slice trialDivisors layout 143 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_131072 : BitSieve.Slice trialDivisors layout 143 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_147456 : BitSieve.Slice trialDivisors layout 143 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_163840 : BitSieve.Slice trialDivisors layout 143 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_180224 : BitSieve.Slice trialDivisors layout 143 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_196608 : BitSieve.Slice trialDivisors layout 143 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_212992 : BitSieve.Slice trialDivisors layout 143 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_229376 : BitSieve.Slice trialDivisors layout 143 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_245760 : BitSieve.Slice trialDivisors layout 143 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_262144 : BitSieve.Slice trialDivisors layout 143 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_278528 : BitSieve.Slice trialDivisors layout 143 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_294912 : BitSieve.Slice trialDivisors layout 143 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_311296 : BitSieve.Slice trialDivisors layout 143 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_327680 : BitSieve.Slice trialDivisors layout 143 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_344064 : BitSieve.Slice trialDivisors layout 143 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_360448 : BitSieve.Slice trialDivisors layout 143 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_376832 : BitSieve.Slice trialDivisors layout 143 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_393216 : BitSieve.Slice trialDivisors layout 143 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_409600 : BitSieve.Slice trialDivisors layout 143 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_425984 : BitSieve.Slice trialDivisors layout 143 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_442368 : BitSieve.Slice trialDivisors layout 143 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_458752 : BitSieve.Slice trialDivisors layout 143 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_475136 : BitSieve.Slice trialDivisors layout 143 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_491520 : BitSieve.Slice trialDivisors layout 143 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice143_507904 : BitSieve.Slice trialDivisors layout 143 507904 12566 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask143 : layout.CheckedRange 143 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 520470) (by decide +kernel) (((((slice143_0.append slice143_16384).append (slice143_32768.append slice143_49152)).append ((slice143_65536.append slice143_81920).append (slice143_98304.append slice143_114688))).append (((slice143_131072.append slice143_147456).append (slice143_163840.append slice143_180224)).append ((slice143_196608.append slice143_212992).append (slice143_229376.append slice143_245760)))).append ((((slice143_262144.append slice143_278528).append (slice143_294912.append slice143_311296)).append ((slice143_327680.append slice143_344064).append (slice143_360448.append slice143_376832))).append (((slice143_393216.append slice143_409600).append (slice143_425984.append slice143_442368)).append ((slice143_458752.append slice143_475136).append (slice143_491520.append slice143_507904)))))

theorem windowRange136 : layout.CheckedRange 136 8 :=
  (((mask136.append mask137).append (mask138.append mask139)).append ((mask140.append mask141).append (mask142.append mask143)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart29
