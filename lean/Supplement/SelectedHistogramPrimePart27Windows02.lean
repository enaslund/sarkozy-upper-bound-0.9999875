module

public import Supplement.SelectedHistogramPrimePart27Layout
public import Supplement.SelectedHistogramSieveWindows

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart27

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem slice16_0 : BitSieve.Slice trialDivisors layout 16 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_16384 : BitSieve.Slice trialDivisors layout 16 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_32768 : BitSieve.Slice trialDivisors layout 16 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_49152 : BitSieve.Slice trialDivisors layout 16 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_65536 : BitSieve.Slice trialDivisors layout 16 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_81920 : BitSieve.Slice trialDivisors layout 16 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_98304 : BitSieve.Slice trialDivisors layout 16 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_114688 : BitSieve.Slice trialDivisors layout 16 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_131072 : BitSieve.Slice trialDivisors layout 16 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_147456 : BitSieve.Slice trialDivisors layout 16 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_163840 : BitSieve.Slice trialDivisors layout 16 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_180224 : BitSieve.Slice trialDivisors layout 16 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_196608 : BitSieve.Slice trialDivisors layout 16 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_212992 : BitSieve.Slice trialDivisors layout 16 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_229376 : BitSieve.Slice trialDivisors layout 16 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_245760 : BitSieve.Slice trialDivisors layout 16 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_262144 : BitSieve.Slice trialDivisors layout 16 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_278528 : BitSieve.Slice trialDivisors layout 16 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_294912 : BitSieve.Slice trialDivisors layout 16 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice16_311296 : BitSieve.Slice trialDivisors layout 16 311296 12777 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask16 : layout.CheckedRange 16 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 324073) (by decide +kernel) ((((slice16_0.append slice16_16384).append (slice16_32768.append (slice16_49152.append slice16_65536))).append ((slice16_81920.append slice16_98304).append (slice16_114688.append (slice16_131072.append slice16_147456)))).append (((slice16_163840.append slice16_180224).append (slice16_196608.append (slice16_212992.append slice16_229376))).append ((slice16_245760.append slice16_262144).append (slice16_278528.append (slice16_294912.append slice16_311296)))))

private theorem slice17_0 : BitSieve.Slice trialDivisors layout 17 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_16384 : BitSieve.Slice trialDivisors layout 17 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_32768 : BitSieve.Slice trialDivisors layout 17 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_49152 : BitSieve.Slice trialDivisors layout 17 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_65536 : BitSieve.Slice trialDivisors layout 17 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_81920 : BitSieve.Slice trialDivisors layout 17 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_98304 : BitSieve.Slice trialDivisors layout 17 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_114688 : BitSieve.Slice trialDivisors layout 17 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_131072 : BitSieve.Slice trialDivisors layout 17 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_147456 : BitSieve.Slice trialDivisors layout 17 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_163840 : BitSieve.Slice trialDivisors layout 17 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_180224 : BitSieve.Slice trialDivisors layout 17 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_196608 : BitSieve.Slice trialDivisors layout 17 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_212992 : BitSieve.Slice trialDivisors layout 17 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_229376 : BitSieve.Slice trialDivisors layout 17 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_245760 : BitSieve.Slice trialDivisors layout 17 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_262144 : BitSieve.Slice trialDivisors layout 17 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_278528 : BitSieve.Slice trialDivisors layout 17 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_294912 : BitSieve.Slice trialDivisors layout 17 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice17_311296 : BitSieve.Slice trialDivisors layout 17 311296 13102 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask17 : layout.CheckedRange 17 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 324398) (by decide +kernel) ((((slice17_0.append slice17_16384).append (slice17_32768.append (slice17_49152.append slice17_65536))).append ((slice17_81920.append slice17_98304).append (slice17_114688.append (slice17_131072.append slice17_147456)))).append (((slice17_163840.append slice17_180224).append (slice17_196608.append (slice17_212992.append slice17_229376))).append ((slice17_245760.append slice17_262144).append (slice17_278528.append (slice17_294912.append slice17_311296)))))

private theorem slice18_0 : BitSieve.Slice trialDivisors layout 18 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_16384 : BitSieve.Slice trialDivisors layout 18 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_32768 : BitSieve.Slice trialDivisors layout 18 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_49152 : BitSieve.Slice trialDivisors layout 18 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_65536 : BitSieve.Slice trialDivisors layout 18 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_81920 : BitSieve.Slice trialDivisors layout 18 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_98304 : BitSieve.Slice trialDivisors layout 18 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_114688 : BitSieve.Slice trialDivisors layout 18 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_131072 : BitSieve.Slice trialDivisors layout 18 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_147456 : BitSieve.Slice trialDivisors layout 18 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_163840 : BitSieve.Slice trialDivisors layout 18 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_180224 : BitSieve.Slice trialDivisors layout 18 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_196608 : BitSieve.Slice trialDivisors layout 18 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_212992 : BitSieve.Slice trialDivisors layout 18 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_229376 : BitSieve.Slice trialDivisors layout 18 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_245760 : BitSieve.Slice trialDivisors layout 18 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_262144 : BitSieve.Slice trialDivisors layout 18 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_278528 : BitSieve.Slice trialDivisors layout 18 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_294912 : BitSieve.Slice trialDivisors layout 18 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice18_311296 : BitSieve.Slice trialDivisors layout 18 311296 13425 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask18 : layout.CheckedRange 18 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 324721) (by decide +kernel) ((((slice18_0.append slice18_16384).append (slice18_32768.append (slice18_49152.append slice18_65536))).append ((slice18_81920.append slice18_98304).append (slice18_114688.append (slice18_131072.append slice18_147456)))).append (((slice18_163840.append slice18_180224).append (slice18_196608.append (slice18_212992.append slice18_229376))).append ((slice18_245760.append slice18_262144).append (slice18_278528.append (slice18_294912.append slice18_311296)))))

private theorem slice19_0 : BitSieve.Slice trialDivisors layout 19 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_16384 : BitSieve.Slice trialDivisors layout 19 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_32768 : BitSieve.Slice trialDivisors layout 19 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_49152 : BitSieve.Slice trialDivisors layout 19 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_65536 : BitSieve.Slice trialDivisors layout 19 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_81920 : BitSieve.Slice trialDivisors layout 19 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_98304 : BitSieve.Slice trialDivisors layout 19 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_114688 : BitSieve.Slice trialDivisors layout 19 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_131072 : BitSieve.Slice trialDivisors layout 19 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_147456 : BitSieve.Slice trialDivisors layout 19 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_163840 : BitSieve.Slice trialDivisors layout 19 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_180224 : BitSieve.Slice trialDivisors layout 19 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_196608 : BitSieve.Slice trialDivisors layout 19 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_212992 : BitSieve.Slice trialDivisors layout 19 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_229376 : BitSieve.Slice trialDivisors layout 19 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_245760 : BitSieve.Slice trialDivisors layout 19 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_262144 : BitSieve.Slice trialDivisors layout 19 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_278528 : BitSieve.Slice trialDivisors layout 19 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_294912 : BitSieve.Slice trialDivisors layout 19 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice19_311296 : BitSieve.Slice trialDivisors layout 19 311296 13751 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask19 : layout.CheckedRange 19 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 325047) (by decide +kernel) ((((slice19_0.append slice19_16384).append (slice19_32768.append (slice19_49152.append slice19_65536))).append ((slice19_81920.append slice19_98304).append (slice19_114688.append (slice19_131072.append slice19_147456)))).append (((slice19_163840.append slice19_180224).append (slice19_196608.append (slice19_212992.append slice19_229376))).append ((slice19_245760.append slice19_262144).append (slice19_278528.append (slice19_294912.append slice19_311296)))))

private theorem slice20_0 : BitSieve.Slice trialDivisors layout 20 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_16384 : BitSieve.Slice trialDivisors layout 20 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_32768 : BitSieve.Slice trialDivisors layout 20 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_49152 : BitSieve.Slice trialDivisors layout 20 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_65536 : BitSieve.Slice trialDivisors layout 20 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_81920 : BitSieve.Slice trialDivisors layout 20 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_98304 : BitSieve.Slice trialDivisors layout 20 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_114688 : BitSieve.Slice trialDivisors layout 20 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_131072 : BitSieve.Slice trialDivisors layout 20 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_147456 : BitSieve.Slice trialDivisors layout 20 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_163840 : BitSieve.Slice trialDivisors layout 20 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_180224 : BitSieve.Slice trialDivisors layout 20 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_196608 : BitSieve.Slice trialDivisors layout 20 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_212992 : BitSieve.Slice trialDivisors layout 20 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_229376 : BitSieve.Slice trialDivisors layout 20 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_245760 : BitSieve.Slice trialDivisors layout 20 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_262144 : BitSieve.Slice trialDivisors layout 20 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_278528 : BitSieve.Slice trialDivisors layout 20 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_294912 : BitSieve.Slice trialDivisors layout 20 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice20_311296 : BitSieve.Slice trialDivisors layout 20 311296 14075 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask20 : layout.CheckedRange 20 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 325371) (by decide +kernel) ((((slice20_0.append slice20_16384).append (slice20_32768.append (slice20_49152.append slice20_65536))).append ((slice20_81920.append slice20_98304).append (slice20_114688.append (slice20_131072.append slice20_147456)))).append (((slice20_163840.append slice20_180224).append (slice20_196608.append (slice20_212992.append slice20_229376))).append ((slice20_245760.append slice20_262144).append (slice20_278528.append (slice20_294912.append slice20_311296)))))

private theorem slice21_0 : BitSieve.Slice trialDivisors layout 21 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_16384 : BitSieve.Slice trialDivisors layout 21 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_32768 : BitSieve.Slice trialDivisors layout 21 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_49152 : BitSieve.Slice trialDivisors layout 21 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_65536 : BitSieve.Slice trialDivisors layout 21 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_81920 : BitSieve.Slice trialDivisors layout 21 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_98304 : BitSieve.Slice trialDivisors layout 21 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_114688 : BitSieve.Slice trialDivisors layout 21 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_131072 : BitSieve.Slice trialDivisors layout 21 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_147456 : BitSieve.Slice trialDivisors layout 21 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_163840 : BitSieve.Slice trialDivisors layout 21 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_180224 : BitSieve.Slice trialDivisors layout 21 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_196608 : BitSieve.Slice trialDivisors layout 21 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_212992 : BitSieve.Slice trialDivisors layout 21 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_229376 : BitSieve.Slice trialDivisors layout 21 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_245760 : BitSieve.Slice trialDivisors layout 21 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_262144 : BitSieve.Slice trialDivisors layout 21 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_278528 : BitSieve.Slice trialDivisors layout 21 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_294912 : BitSieve.Slice trialDivisors layout 21 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice21_311296 : BitSieve.Slice trialDivisors layout 21 311296 14401 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask21 : layout.CheckedRange 21 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 325697) (by decide +kernel) ((((slice21_0.append slice21_16384).append (slice21_32768.append (slice21_49152.append slice21_65536))).append ((slice21_81920.append slice21_98304).append (slice21_114688.append (slice21_131072.append slice21_147456)))).append (((slice21_163840.append slice21_180224).append (slice21_196608.append (slice21_212992.append slice21_229376))).append ((slice21_245760.append slice21_262144).append (slice21_278528.append (slice21_294912.append slice21_311296)))))

private theorem slice22_0 : BitSieve.Slice trialDivisors layout 22 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_16384 : BitSieve.Slice trialDivisors layout 22 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_32768 : BitSieve.Slice trialDivisors layout 22 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_49152 : BitSieve.Slice trialDivisors layout 22 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_65536 : BitSieve.Slice trialDivisors layout 22 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_81920 : BitSieve.Slice trialDivisors layout 22 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_98304 : BitSieve.Slice trialDivisors layout 22 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_114688 : BitSieve.Slice trialDivisors layout 22 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_131072 : BitSieve.Slice trialDivisors layout 22 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_147456 : BitSieve.Slice trialDivisors layout 22 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_163840 : BitSieve.Slice trialDivisors layout 22 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_180224 : BitSieve.Slice trialDivisors layout 22 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_196608 : BitSieve.Slice trialDivisors layout 22 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_212992 : BitSieve.Slice trialDivisors layout 22 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_229376 : BitSieve.Slice trialDivisors layout 22 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_245760 : BitSieve.Slice trialDivisors layout 22 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_262144 : BitSieve.Slice trialDivisors layout 22 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_278528 : BitSieve.Slice trialDivisors layout 22 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_294912 : BitSieve.Slice trialDivisors layout 22 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice22_311296 : BitSieve.Slice trialDivisors layout 22 311296 14727 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask22 : layout.CheckedRange 22 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 326023) (by decide +kernel) ((((slice22_0.append slice22_16384).append (slice22_32768.append (slice22_49152.append slice22_65536))).append ((slice22_81920.append slice22_98304).append (slice22_114688.append (slice22_131072.append slice22_147456)))).append (((slice22_163840.append slice22_180224).append (slice22_196608.append (slice22_212992.append slice22_229376))).append ((slice22_245760.append slice22_262144).append (slice22_278528.append (slice22_294912.append slice22_311296)))))

private theorem slice23_0 : BitSieve.Slice trialDivisors layout 23 0 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_16384 : BitSieve.Slice trialDivisors layout 23 16384 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_32768 : BitSieve.Slice trialDivisors layout 23 32768 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_49152 : BitSieve.Slice trialDivisors layout 23 49152 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_65536 : BitSieve.Slice trialDivisors layout 23 65536 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_81920 : BitSieve.Slice trialDivisors layout 23 81920 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_98304 : BitSieve.Slice trialDivisors layout 23 98304 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_114688 : BitSieve.Slice trialDivisors layout 23 114688 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_131072 : BitSieve.Slice trialDivisors layout 23 131072 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_147456 : BitSieve.Slice trialDivisors layout 23 147456 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_163840 : BitSieve.Slice trialDivisors layout 23 163840 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_180224 : BitSieve.Slice trialDivisors layout 23 180224 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_196608 : BitSieve.Slice trialDivisors layout 23 196608 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_212992 : BitSieve.Slice trialDivisors layout 23 212992 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_229376 : BitSieve.Slice trialDivisors layout 23 229376 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_245760 : BitSieve.Slice trialDivisors layout 23 245760 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_262144 : BitSieve.Slice trialDivisors layout 23 262144 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_278528 : BitSieve.Slice trialDivisors layout 23 278528 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_294912 : BitSieve.Slice trialDivisors layout 23 294912 16384 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem slice23_311296 : BitSieve.Slice trialDivisors layout 23 311296 15052 :=
  BitSieve.slice_of_window odd_trials (by decide +kernel) (by decide +kernel)

private theorem mask23 : layout.CheckedRange 23 1 := by
  apply BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide)
  intro t
  have ht : (t:ℕ) = 0 := by omega
  rw [ht,Nat.add_zero]
  exact BitSieve.matches_of_slices (length := 326348) (by decide +kernel) ((((slice23_0.append slice23_16384).append (slice23_32768.append (slice23_49152.append slice23_65536))).append ((slice23_81920.append slice23_98304).append (slice23_114688.append (slice23_131072.append slice23_147456)))).append (((slice23_163840.append slice23_180224).append (slice23_196608.append (slice23_212992.append slice23_229376))).append ((slice23_245760.append slice23_262144).append (slice23_278528.append (slice23_294912.append slice23_311296)))))

theorem windowRange16 : layout.CheckedRange 16 8 :=
  (((mask16.append mask17).append (mask18.append mask19)).append ((mask20.append mask21).append (mask22.append mask23)))

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart27
