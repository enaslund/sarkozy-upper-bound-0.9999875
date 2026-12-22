module

public import Supplement.PhysicalEnvelopeIdentificationVerifiedTail
public import Sarkozy.MainFinalF1c.Tail

/-! The conductor-weighted coarse repair and deletion budgets of the
corrected twelve-query family, at the admissible decay exponents. -/
@[expose] public section

namespace Sarkozy.RecordInduction.TailIdentification

open Finset Sarkozy.PartV Sarkozy.PartVRecords Sarkozy.TailPrices Sarkozy.MainFinalF1c
  Sarkozy.RecordExpansion

variable {p : ℕ} [Fact p.Prime] (w : Target.Weil) (h4 : P4 ≤ p)

/-- The symmetric charge includes all actual deleted mass and the skew
charge includes only the changes. Keeping the raw weights gives an upper bound
also after division by the old reference normalizer. -/
noncomputable def twoCharges :=
  repairCharge w h4 .sym + piDel (tailR p) + repairCharge w h4 .skew

theorem twoCharges_le : twoCharges w h4 ≤ (2^103+2^102) * tailR p ^ 3 := by
  have hs := physical_repair_sum w h4 .sym
  have ha := physical_repair_sum w h4 .skew
  have hd := MainFinalF1c.piDel_le (tailR_nonneg p) (tailR_le h4)
  have hc : (2:ℝ)^102 + kS ≤ 2^103 := by norm_num [kS]
  have hm := mul_le_mul_of_nonneg_right hc (pow_nonneg (tailR_nonneg p) 3)
  unfold twoCharges
  linarith only [hs,ha,hd,hm]

theorem physical_tail_budget {ι : Type} (s : Finset ι) (pr : ι → ℕ)
    [∀ i, Fact (pr i).Prime] (hinj : Set.InjOn pr s) (large : ∀ i, P4 ≤ pr i)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1/1024) :
    ∑ i ∈ s, twoCharges w (large i) * (pr i : ℝ) ^ (2*a) < 1/10^44 := by
  have h := sum_le_tail s pr hinj (fun i _ => large i) ha0 ha
    (by norm_num : 0 ≤ (2:ℝ)^103+2^102) _ (fun i _ =>
      price_le_of_poly (large i) a (fun r => (2^103+2^102)*r^3) (fun _ _ _ => le_rfl) (twoCharges_le w (large i)))
  exact h.trans_lt (by norm_num)

end Sarkozy.RecordInduction.TailIdentification
