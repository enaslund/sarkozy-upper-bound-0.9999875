module

public import Supplement.SelectedHistogramPrimePart29Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart29

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice144_0 : BitSieve.Slice trialDivisors layout 144 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_16384 : BitSieve.Slice trialDivisors layout 144 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_32768 : BitSieve.Slice trialDivisors layout 144 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_49152 : BitSieve.Slice trialDivisors layout 144 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_65536 : BitSieve.Slice trialDivisors layout 144 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_81920 : BitSieve.Slice trialDivisors layout 144 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_98304 : BitSieve.Slice trialDivisors layout 144 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_114688 : BitSieve.Slice trialDivisors layout 144 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_131072 : BitSieve.Slice trialDivisors layout 144 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_147456 : BitSieve.Slice trialDivisors layout 144 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_163840 : BitSieve.Slice trialDivisors layout 144 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_180224 : BitSieve.Slice trialDivisors layout 144 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_196608 : BitSieve.Slice trialDivisors layout 144 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_212992 : BitSieve.Slice trialDivisors layout 144 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_229376 : BitSieve.Slice trialDivisors layout 144 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_245760 : BitSieve.Slice trialDivisors layout 144 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_262144 : BitSieve.Slice trialDivisors layout 144 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_278528 : BitSieve.Slice trialDivisors layout 144 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_294912 : BitSieve.Slice trialDivisors layout 144 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_311296 : BitSieve.Slice trialDivisors layout 144 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_327680 : BitSieve.Slice trialDivisors layout 144 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_344064 : BitSieve.Slice trialDivisors layout 144 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_360448 : BitSieve.Slice trialDivisors layout 144 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_376832 : BitSieve.Slice trialDivisors layout 144 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_393216 : BitSieve.Slice trialDivisors layout 144 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_409600 : BitSieve.Slice trialDivisors layout 144 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_425984 : BitSieve.Slice trialDivisors layout 144 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_442368 : BitSieve.Slice trialDivisors layout 144 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_458752 : BitSieve.Slice trialDivisors layout 144 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_475136 : BitSieve.Slice trialDivisors layout 144 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_491520 : BitSieve.Slice trialDivisors layout 144 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice144_507904 : BitSieve.Slice trialDivisors layout 144 507904 13086 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask144 : layout.CheckedRange 144 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 520990) (by decide +kernel) (((((slice144_0.append slice144_16384).append (slice144_32768.append slice144_49152)).append ((slice144_65536.append slice144_81920).append (slice144_98304.append slice144_114688))).append (((slice144_131072.append slice144_147456).append (slice144_163840.append slice144_180224)).append ((slice144_196608.append slice144_212992).append (slice144_229376.append slice144_245760)))).append ((((slice144_262144.append slice144_278528).append (slice144_294912.append slice144_311296)).append ((slice144_327680.append slice144_344064).append (slice144_360448.append slice144_376832))).append (((slice144_393216.append slice144_409600).append (slice144_425984.append slice144_442368)).append ((slice144_458752.append slice144_475136).append (slice144_491520.append slice144_507904)))))

private theorem slice145_0 : BitSieve.Slice trialDivisors layout 145 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_16384 : BitSieve.Slice trialDivisors layout 145 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_32768 : BitSieve.Slice trialDivisors layout 145 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_49152 : BitSieve.Slice trialDivisors layout 145 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_65536 : BitSieve.Slice trialDivisors layout 145 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_81920 : BitSieve.Slice trialDivisors layout 145 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_98304 : BitSieve.Slice trialDivisors layout 145 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_114688 : BitSieve.Slice trialDivisors layout 145 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_131072 : BitSieve.Slice trialDivisors layout 145 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_147456 : BitSieve.Slice trialDivisors layout 145 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_163840 : BitSieve.Slice trialDivisors layout 145 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_180224 : BitSieve.Slice trialDivisors layout 145 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_196608 : BitSieve.Slice trialDivisors layout 145 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_212992 : BitSieve.Slice trialDivisors layout 145 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_229376 : BitSieve.Slice trialDivisors layout 145 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_245760 : BitSieve.Slice trialDivisors layout 145 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_262144 : BitSieve.Slice trialDivisors layout 145 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_278528 : BitSieve.Slice trialDivisors layout 145 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_294912 : BitSieve.Slice trialDivisors layout 145 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_311296 : BitSieve.Slice trialDivisors layout 145 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_327680 : BitSieve.Slice trialDivisors layout 145 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_344064 : BitSieve.Slice trialDivisors layout 145 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_360448 : BitSieve.Slice trialDivisors layout 145 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_376832 : BitSieve.Slice trialDivisors layout 145 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_393216 : BitSieve.Slice trialDivisors layout 145 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_409600 : BitSieve.Slice trialDivisors layout 145 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_425984 : BitSieve.Slice trialDivisors layout 145 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_442368 : BitSieve.Slice trialDivisors layout 145 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_458752 : BitSieve.Slice trialDivisors layout 145 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_475136 : BitSieve.Slice trialDivisors layout 145 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_491520 : BitSieve.Slice trialDivisors layout 145 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice145_507904 : BitSieve.Slice trialDivisors layout 145 507904 13608 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask145 : layout.CheckedRange 145 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 521512) (by decide +kernel) (((((slice145_0.append slice145_16384).append (slice145_32768.append slice145_49152)).append ((slice145_65536.append slice145_81920).append (slice145_98304.append slice145_114688))).append (((slice145_131072.append slice145_147456).append (slice145_163840.append slice145_180224)).append ((slice145_196608.append slice145_212992).append (slice145_229376.append slice145_245760)))).append ((((slice145_262144.append slice145_278528).append (slice145_294912.append slice145_311296)).append ((slice145_327680.append slice145_344064).append (slice145_360448.append slice145_376832))).append (((slice145_393216.append slice145_409600).append (slice145_425984.append slice145_442368)).append ((slice145_458752.append slice145_475136).append (slice145_491520.append slice145_507904)))))

private theorem slice146_0 : BitSieve.Slice trialDivisors layout 146 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_16384 : BitSieve.Slice trialDivisors layout 146 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_32768 : BitSieve.Slice trialDivisors layout 146 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_49152 : BitSieve.Slice trialDivisors layout 146 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_65536 : BitSieve.Slice trialDivisors layout 146 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_81920 : BitSieve.Slice trialDivisors layout 146 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_98304 : BitSieve.Slice trialDivisors layout 146 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_114688 : BitSieve.Slice trialDivisors layout 146 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_131072 : BitSieve.Slice trialDivisors layout 146 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_147456 : BitSieve.Slice trialDivisors layout 146 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_163840 : BitSieve.Slice trialDivisors layout 146 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_180224 : BitSieve.Slice trialDivisors layout 146 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_196608 : BitSieve.Slice trialDivisors layout 146 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_212992 : BitSieve.Slice trialDivisors layout 146 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_229376 : BitSieve.Slice trialDivisors layout 146 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_245760 : BitSieve.Slice trialDivisors layout 146 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_262144 : BitSieve.Slice trialDivisors layout 146 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_278528 : BitSieve.Slice trialDivisors layout 146 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_294912 : BitSieve.Slice trialDivisors layout 146 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_311296 : BitSieve.Slice trialDivisors layout 146 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_327680 : BitSieve.Slice trialDivisors layout 146 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_344064 : BitSieve.Slice trialDivisors layout 146 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_360448 : BitSieve.Slice trialDivisors layout 146 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_376832 : BitSieve.Slice trialDivisors layout 146 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_393216 : BitSieve.Slice trialDivisors layout 146 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_409600 : BitSieve.Slice trialDivisors layout 146 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_425984 : BitSieve.Slice trialDivisors layout 146 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_442368 : BitSieve.Slice trialDivisors layout 146 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_458752 : BitSieve.Slice trialDivisors layout 146 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_475136 : BitSieve.Slice trialDivisors layout 146 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_491520 : BitSieve.Slice trialDivisors layout 146 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice146_507904 : BitSieve.Slice trialDivisors layout 146 507904 14129 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask146 : layout.CheckedRange 146 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 522033) (by decide +kernel) (((((slice146_0.append slice146_16384).append (slice146_32768.append slice146_49152)).append ((slice146_65536.append slice146_81920).append (slice146_98304.append slice146_114688))).append (((slice146_131072.append slice146_147456).append (slice146_163840.append slice146_180224)).append ((slice146_196608.append slice146_212992).append (slice146_229376.append slice146_245760)))).append ((((slice146_262144.append slice146_278528).append (slice146_294912.append slice146_311296)).append ((slice146_327680.append slice146_344064).append (slice146_360448.append slice146_376832))).append (((slice146_393216.append slice146_409600).append (slice146_425984.append slice146_442368)).append ((slice146_458752.append slice146_475136).append (slice146_491520.append slice146_507904)))))

private theorem slice147_0 : BitSieve.Slice trialDivisors layout 147 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_16384 : BitSieve.Slice trialDivisors layout 147 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_32768 : BitSieve.Slice trialDivisors layout 147 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_49152 : BitSieve.Slice trialDivisors layout 147 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_65536 : BitSieve.Slice trialDivisors layout 147 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_81920 : BitSieve.Slice trialDivisors layout 147 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_98304 : BitSieve.Slice trialDivisors layout 147 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_114688 : BitSieve.Slice trialDivisors layout 147 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_131072 : BitSieve.Slice trialDivisors layout 147 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_147456 : BitSieve.Slice trialDivisors layout 147 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_163840 : BitSieve.Slice trialDivisors layout 147 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_180224 : BitSieve.Slice trialDivisors layout 147 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_196608 : BitSieve.Slice trialDivisors layout 147 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_212992 : BitSieve.Slice trialDivisors layout 147 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_229376 : BitSieve.Slice trialDivisors layout 147 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_245760 : BitSieve.Slice trialDivisors layout 147 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_262144 : BitSieve.Slice trialDivisors layout 147 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_278528 : BitSieve.Slice trialDivisors layout 147 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_294912 : BitSieve.Slice trialDivisors layout 147 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_311296 : BitSieve.Slice trialDivisors layout 147 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_327680 : BitSieve.Slice trialDivisors layout 147 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_344064 : BitSieve.Slice trialDivisors layout 147 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_360448 : BitSieve.Slice trialDivisors layout 147 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_376832 : BitSieve.Slice trialDivisors layout 147 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_393216 : BitSieve.Slice trialDivisors layout 147 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_409600 : BitSieve.Slice trialDivisors layout 147 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_425984 : BitSieve.Slice trialDivisors layout 147 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_442368 : BitSieve.Slice trialDivisors layout 147 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_458752 : BitSieve.Slice trialDivisors layout 147 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_475136 : BitSieve.Slice trialDivisors layout 147 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_491520 : BitSieve.Slice trialDivisors layout 147 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice147_507904 : BitSieve.Slice trialDivisors layout 147 507904 14651 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask147 : layout.CheckedRange 147 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 522555) (by decide +kernel) (((((slice147_0.append slice147_16384).append (slice147_32768.append slice147_49152)).append ((slice147_65536.append slice147_81920).append (slice147_98304.append slice147_114688))).append (((slice147_131072.append slice147_147456).append (slice147_163840.append slice147_180224)).append ((slice147_196608.append slice147_212992).append (slice147_229376.append slice147_245760)))).append ((((slice147_262144.append slice147_278528).append (slice147_294912.append slice147_311296)).append ((slice147_327680.append slice147_344064).append (slice147_360448.append slice147_376832))).append (((slice147_393216.append slice147_409600).append (slice147_425984.append slice147_442368)).append ((slice147_458752.append slice147_475136).append (slice147_491520.append slice147_507904)))))

private theorem slice148_0 : BitSieve.Slice trialDivisors layout 148 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_16384 : BitSieve.Slice trialDivisors layout 148 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_32768 : BitSieve.Slice trialDivisors layout 148 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_49152 : BitSieve.Slice trialDivisors layout 148 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_65536 : BitSieve.Slice trialDivisors layout 148 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_81920 : BitSieve.Slice trialDivisors layout 148 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_98304 : BitSieve.Slice trialDivisors layout 148 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_114688 : BitSieve.Slice trialDivisors layout 148 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_131072 : BitSieve.Slice trialDivisors layout 148 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_147456 : BitSieve.Slice trialDivisors layout 148 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_163840 : BitSieve.Slice trialDivisors layout 148 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_180224 : BitSieve.Slice trialDivisors layout 148 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_196608 : BitSieve.Slice trialDivisors layout 148 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_212992 : BitSieve.Slice trialDivisors layout 148 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_229376 : BitSieve.Slice trialDivisors layout 148 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_245760 : BitSieve.Slice trialDivisors layout 148 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_262144 : BitSieve.Slice trialDivisors layout 148 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_278528 : BitSieve.Slice trialDivisors layout 148 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_294912 : BitSieve.Slice trialDivisors layout 148 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_311296 : BitSieve.Slice trialDivisors layout 148 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_327680 : BitSieve.Slice trialDivisors layout 148 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_344064 : BitSieve.Slice trialDivisors layout 148 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_360448 : BitSieve.Slice trialDivisors layout 148 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_376832 : BitSieve.Slice trialDivisors layout 148 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_393216 : BitSieve.Slice trialDivisors layout 148 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_409600 : BitSieve.Slice trialDivisors layout 148 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_425984 : BitSieve.Slice trialDivisors layout 148 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_442368 : BitSieve.Slice trialDivisors layout 148 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_458752 : BitSieve.Slice trialDivisors layout 148 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_475136 : BitSieve.Slice trialDivisors layout 148 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_491520 : BitSieve.Slice trialDivisors layout 148 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice148_507904 : BitSieve.Slice trialDivisors layout 148 507904 15173 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask148 : layout.CheckedRange 148 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 523077) (by decide +kernel) (((((slice148_0.append slice148_16384).append (slice148_32768.append slice148_49152)).append ((slice148_65536.append slice148_81920).append (slice148_98304.append slice148_114688))).append (((slice148_131072.append slice148_147456).append (slice148_163840.append slice148_180224)).append ((slice148_196608.append slice148_212992).append (slice148_229376.append slice148_245760)))).append ((((slice148_262144.append slice148_278528).append (slice148_294912.append slice148_311296)).append ((slice148_327680.append slice148_344064).append (slice148_360448.append slice148_376832))).append (((slice148_393216.append slice148_409600).append (slice148_425984.append slice148_442368)).append ((slice148_458752.append slice148_475136).append (slice148_491520.append slice148_507904)))))

private theorem slice149_0 : BitSieve.Slice trialDivisors layout 149 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_16384 : BitSieve.Slice trialDivisors layout 149 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_32768 : BitSieve.Slice trialDivisors layout 149 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_49152 : BitSieve.Slice trialDivisors layout 149 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_65536 : BitSieve.Slice trialDivisors layout 149 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_81920 : BitSieve.Slice trialDivisors layout 149 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_98304 : BitSieve.Slice trialDivisors layout 149 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_114688 : BitSieve.Slice trialDivisors layout 149 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_131072 : BitSieve.Slice trialDivisors layout 149 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_147456 : BitSieve.Slice trialDivisors layout 149 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_163840 : BitSieve.Slice trialDivisors layout 149 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_180224 : BitSieve.Slice trialDivisors layout 149 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_196608 : BitSieve.Slice trialDivisors layout 149 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_212992 : BitSieve.Slice trialDivisors layout 149 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_229376 : BitSieve.Slice trialDivisors layout 149 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_245760 : BitSieve.Slice trialDivisors layout 149 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_262144 : BitSieve.Slice trialDivisors layout 149 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_278528 : BitSieve.Slice trialDivisors layout 149 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_294912 : BitSieve.Slice trialDivisors layout 149 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_311296 : BitSieve.Slice trialDivisors layout 149 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_327680 : BitSieve.Slice trialDivisors layout 149 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_344064 : BitSieve.Slice trialDivisors layout 149 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_360448 : BitSieve.Slice trialDivisors layout 149 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_376832 : BitSieve.Slice trialDivisors layout 149 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_393216 : BitSieve.Slice trialDivisors layout 149 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_409600 : BitSieve.Slice trialDivisors layout 149 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_425984 : BitSieve.Slice trialDivisors layout 149 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_442368 : BitSieve.Slice trialDivisors layout 149 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_458752 : BitSieve.Slice trialDivisors layout 149 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_475136 : BitSieve.Slice trialDivisors layout 149 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_491520 : BitSieve.Slice trialDivisors layout 149 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice149_507904 : BitSieve.Slice trialDivisors layout 149 507904 15697 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask149 : layout.CheckedRange 149 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 523601) (by decide +kernel) (((((slice149_0.append slice149_16384).append (slice149_32768.append slice149_49152)).append ((slice149_65536.append slice149_81920).append (slice149_98304.append slice149_114688))).append (((slice149_131072.append slice149_147456).append (slice149_163840.append slice149_180224)).append ((slice149_196608.append slice149_212992).append (slice149_229376.append slice149_245760)))).append ((((slice149_262144.append slice149_278528).append (slice149_294912.append slice149_311296)).append ((slice149_327680.append slice149_344064).append (slice149_360448.append slice149_376832))).append (((slice149_393216.append slice149_409600).append (slice149_425984.append slice149_442368)).append ((slice149_458752.append slice149_475136).append (slice149_491520.append slice149_507904)))))

private theorem slice150_0 : BitSieve.Slice trialDivisors layout 150 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_16384 : BitSieve.Slice trialDivisors layout 150 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_32768 : BitSieve.Slice trialDivisors layout 150 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_49152 : BitSieve.Slice trialDivisors layout 150 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_65536 : BitSieve.Slice trialDivisors layout 150 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_81920 : BitSieve.Slice trialDivisors layout 150 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_98304 : BitSieve.Slice trialDivisors layout 150 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_114688 : BitSieve.Slice trialDivisors layout 150 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_131072 : BitSieve.Slice trialDivisors layout 150 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_147456 : BitSieve.Slice trialDivisors layout 150 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_163840 : BitSieve.Slice trialDivisors layout 150 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_180224 : BitSieve.Slice trialDivisors layout 150 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_196608 : BitSieve.Slice trialDivisors layout 150 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_212992 : BitSieve.Slice trialDivisors layout 150 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_229376 : BitSieve.Slice trialDivisors layout 150 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_245760 : BitSieve.Slice trialDivisors layout 150 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_262144 : BitSieve.Slice trialDivisors layout 150 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_278528 : BitSieve.Slice trialDivisors layout 150 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_294912 : BitSieve.Slice trialDivisors layout 150 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_311296 : BitSieve.Slice trialDivisors layout 150 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_327680 : BitSieve.Slice trialDivisors layout 150 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_344064 : BitSieve.Slice trialDivisors layout 150 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_360448 : BitSieve.Slice trialDivisors layout 150 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_376832 : BitSieve.Slice trialDivisors layout 150 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_393216 : BitSieve.Slice trialDivisors layout 150 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_409600 : BitSieve.Slice trialDivisors layout 150 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_425984 : BitSieve.Slice trialDivisors layout 150 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_442368 : BitSieve.Slice trialDivisors layout 150 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_458752 : BitSieve.Slice trialDivisors layout 150 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_475136 : BitSieve.Slice trialDivisors layout 150 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_491520 : BitSieve.Slice trialDivisors layout 150 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice150_507904 : BitSieve.Slice trialDivisors layout 150 507904 16221 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask150 : layout.CheckedRange 150 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 524125) (by decide +kernel) (((((slice150_0.append slice150_16384).append (slice150_32768.append slice150_49152)).append ((slice150_65536.append slice150_81920).append (slice150_98304.append slice150_114688))).append (((slice150_131072.append slice150_147456).append (slice150_163840.append slice150_180224)).append ((slice150_196608.append slice150_212992).append (slice150_229376.append slice150_245760)))).append ((((slice150_262144.append slice150_278528).append (slice150_294912.append slice150_311296)).append ((slice150_327680.append slice150_344064).append (slice150_360448.append slice150_376832))).append (((slice150_393216.append slice150_409600).append (slice150_425984.append slice150_442368)).append ((slice150_458752.append slice150_475136).append (slice150_491520.append slice150_507904)))))

private theorem slice151_0 : BitSieve.Slice trialDivisors layout 151 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_16384 : BitSieve.Slice trialDivisors layout 151 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_32768 : BitSieve.Slice trialDivisors layout 151 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_49152 : BitSieve.Slice trialDivisors layout 151 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_65536 : BitSieve.Slice trialDivisors layout 151 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_81920 : BitSieve.Slice trialDivisors layout 151 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_98304 : BitSieve.Slice trialDivisors layout 151 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_114688 : BitSieve.Slice trialDivisors layout 151 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_131072 : BitSieve.Slice trialDivisors layout 151 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_147456 : BitSieve.Slice trialDivisors layout 151 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_163840 : BitSieve.Slice trialDivisors layout 151 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_180224 : BitSieve.Slice trialDivisors layout 151 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_196608 : BitSieve.Slice trialDivisors layout 151 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_212992 : BitSieve.Slice trialDivisors layout 151 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_229376 : BitSieve.Slice trialDivisors layout 151 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_245760 : BitSieve.Slice trialDivisors layout 151 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_262144 : BitSieve.Slice trialDivisors layout 151 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_278528 : BitSieve.Slice trialDivisors layout 151 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_294912 : BitSieve.Slice trialDivisors layout 151 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_311296 : BitSieve.Slice trialDivisors layout 151 311296 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_327680 : BitSieve.Slice trialDivisors layout 151 327680 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_344064 : BitSieve.Slice trialDivisors layout 151 344064 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_360448 : BitSieve.Slice trialDivisors layout 151 360448 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_376832 : BitSieve.Slice trialDivisors layout 151 376832 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_393216 : BitSieve.Slice trialDivisors layout 151 393216 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_409600 : BitSieve.Slice trialDivisors layout 151 409600 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_425984 : BitSieve.Slice trialDivisors layout 151 425984 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_442368 : BitSieve.Slice trialDivisors layout 151 442368 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_458752 : BitSieve.Slice trialDivisors layout 151 458752 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_475136 : BitSieve.Slice trialDivisors layout 151 475136 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_491520 : BitSieve.Slice trialDivisors layout 151 491520 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_507904 : BitSieve.Slice trialDivisors layout 151 507904 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice151_524288 : BitSieve.Slice trialDivisors layout 151 524288 360 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask151 : layout.CheckedRange 151 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 524648) (by decide +kernel) (((((slice151_0.append slice151_16384).append (slice151_32768.append slice151_49152)).append ((slice151_65536.append slice151_81920).append (slice151_98304.append slice151_114688))).append (((slice151_131072.append slice151_147456).append (slice151_163840.append slice151_180224)).append ((slice151_196608.append slice151_212992).append (slice151_229376.append slice151_245760)))).append ((((slice151_262144.append slice151_278528).append (slice151_294912.append slice151_311296)).append ((slice151_327680.append slice151_344064).append (slice151_360448.append slice151_376832))).append (((slice151_393216.append slice151_409600).append (slice151_425984.append slice151_442368)).append ((slice151_458752.append slice151_475136).append (slice151_491520.append (slice151_507904.append slice151_524288))))))

theorem windowRange144 : layout.CheckedRange 144 8 :=
  (((mask144.append mask145).append (mask146.append mask147)).append ((mask148.append mask149).append (mask150.append mask151)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart29
