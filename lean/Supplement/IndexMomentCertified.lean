module

public import Supplement.IndexMomentFast
public import Supplement.IndexMoment.Segment0
public import Supplement.IndexMoment.Segment1
public import Supplement.IndexMoment.Segment2
public import Supplement.IndexMoment.Segment3
public import Supplement.IndexMoment.Segment4
public import Supplement.IndexMoment.Segment5
public import Supplement.IndexMoment.Segment6
public import Supplement.IndexMoment.Segment7
public import Supplement.IndexMoment.Segment8
public import Supplement.IndexMoment.Segment9
public import Supplement.IndexMoment.Segment10
public import Supplement.IndexMoment.Segment11
public import Supplement.IndexMoment.Segment12
public import Supplement.IndexMoment.Segment13
public import Supplement.IndexMoment.Segment14
public import Supplement.IndexMoment.Segment15

/-! The complete finite prime-price certificate at the published exponent. -/

@[expose] public section

namespace Sarkozy.RecordInduction.IndexMoment

open Finset Sarkozy.PartVLaws Sarkozy.MainTarget

/-- The sum over all 634,018 primes of the selected residue class up to the
paper's exclusive cutoff is bounded by the published integer price budget. -/
theorem complete_units :
    ∑ p ∈ indexPrimes PartV.Q3, priceUnits p ≤ 225086592071529875 := by
  apply (sum_le_sum fun p hp => priceUnits_le_integerPrice (three_le_of_mem_indexPrimes hp)).trans
  change ∑ p ∈ indexPrimes (4*4987896+1+1), integerPrice p ≤ _
  rw [IndexCert.sum_indexPrimes_succ_of integerPrice (by decide),
    IndexCert.sum_indexPrimes_succ_of integerPrice (by decide), IndexCert.sum_indexPrimes_eq]
  have r₀ : RangeBound 0 8192 9025137904117920 := ⟨segment0⟩
  have r₁ : RangeBound 8192 630272 70926191752486924 := ⟨segment1⟩
  have h : RangeBound 0 4987896 225086592071529875 :=
    (((r₀.append r₁).append (segment2.append segment3)).append
      ((segment4.append segment5).append (segment6.append segment7))).append
      (((segment8.append segment9).append (segment10.append segment11)).append
        ((segment12.append segment13).append (segment14.append segment15)))
  exact h.upper

/-- The physical depth-64 conductor moment at the published decay fits the
moment channel of every enclosed ledger. -/
theorem certified_moment {d : LedgerInputs.Channel → ℝ} (hd : LedgerInputs.Enclosed d) :
    paperRIAt decay ≤ d .moment :=
  moment_of_unit_sum hd (complete_units.trans (by decide))

private theorem tail_cap (n : ℕ) (h : n + 489548515744352 ≤ 225086592071529875) :
    n ≤ 224597044484255648 := by omega

/-- Discharges the tail hypothesis of the physical cardinality theorem. -/
theorem certified_tail_units :
    ∑ p ∈ indexPrimes PartV.Q3 \ indexPrimes 128, priceUnits p ≤ 224597044484255648 := by
  have h := complete_units
  have hsub := IndexCert.indexPrimes_mono (show 128 ≤ PartV.Q3 by decide)
  rw [← sum_sdiff hsub, prefix128] at h
  exact tail_cap (∑ p ∈ indexPrimes PartV.Q3 \ indexPrimes 128, priceUnits p) h

end Sarkozy.RecordInduction.IndexMoment
