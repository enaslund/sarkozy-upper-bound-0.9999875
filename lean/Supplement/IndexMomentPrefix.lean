module

public import Supplement.IndexMomentArithmetic

/-! The first sixteen odd-prime prices are evaluated in the kernel. -/

@[expose] public section

namespace Sarkozy.RecordInduction.IndexMoment

open Finset Sarkozy.PartVLaws Sarkozy.MainTarget

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem prefix128 : ∑ p ∈ indexPrimes 128, priceUnits p = 489548515744352 := by
  decide +kernel

/-- The part of the integer certificate still needed after the checked prefix. -/
theorem moment_of_tail_units {d : LedgerInputs.Channel → ℝ} (hd : LedgerInputs.Enclosed d)
    (h : ∑ p ∈ indexPrimes PartV.Q3 \ indexPrimes 128, priceUnits p ≤ 224597044484255648) :
    paperRIAt decay ≤ d .moment := by
  apply moment_of_unit_sum hd
  have hsub := IndexCert.indexPrimes_mono (show 128 ≤ PartV.Q3 by decide)
  rw [← sum_sdiff hsub, prefix128]
  exact Nat.add_le_add_right h 489548515744352

end Sarkozy.RecordInduction.IndexMoment
