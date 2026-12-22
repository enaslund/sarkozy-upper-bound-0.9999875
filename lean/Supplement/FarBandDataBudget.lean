module

public import Supplement.FarBandData

/-! Every far-band cell meets the strict length budget in the price replay. -/

@[expose] public section

namespace Sarkozy.RecordInduction.ChargeIntervals.Fixed

open Sarkozy.PartV Sarkozy.PaperNumbers Sarkozy.NumericalFields Sarkozy.HsumProof

private theorem runBudgets : ∀ f : Fin 9, ∀ r ∈ (farBand f).2.2,
    (r.2.2 : ℚ) * (((farBand f).1 : ℚ) + ((r.2.1 + 1 : ℕ) : ℚ) / 128) * log2hi +
      13/50 ≤ ((UpperRecords.CompletionData.record ⟨301 + f.val, by omega⟩).budget : ℚ) := by
  decide +kernel

/-- The last cell of each run maximizes its logarithmic length. Even at this
endpoint the published budget exceeds the length by at least 0.26. -/
theorem far_cell_budget {k : Fin 310} (hk : 301 ≤ k.val) {j : ℕ} (hj : j < bandN k) :
    (bnc k j : ℝ) * Real.log (bx k (j+1)) + 13/50 ≤
      ((UpperRecords.CompletionData.record k).budget : ℝ) := by
  obtain ⟨r,⟨hr,h₁,h₂⟩,-⟩ := far_unique_run hk hj
  have hkf : k = ⟨301 + (farIdx k).val, by omega⟩ := by
    apply Fin.ext
    simp only [farIdx]
    omega
  have hB := runBudgets (farIdx k) r hr
  rw [← hkf] at hB
  have hB' : (r.2.2 : ℝ) * ((farB k : ℝ) + ((r.2.1+1 : ℕ) : ℝ) / 128) * (log2hi : ℝ) +
      13/50 ≤ ((UpperRecords.CompletionData.record k).budget : ℝ) := by
    have hcast := (Rat.cast_le (K := ℝ)).2 hB
    push_cast at hcast
    simpa only [farB, Nat.cast_add, Nat.cast_one] using hcast
  have hj' : ((j+1 : ℕ) : ℝ) ≤ ((r.2.1+1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_succ h₂)
  rw [far_card_of_run hk hr h₁ h₂, far_log k hk]
  apply le_trans _ hB'
  apply add_le_add_left
  rw [← mul_assoc]
  have hs : (farB k : ℝ) + ((j+1 : ℕ) : ℝ) / 128 ≤ (farB k : ℝ) + ((r.2.1+1 : ℕ) : ℝ) / 128 := by
    linarith
  have hn : (0 : ℝ) ≤ r.2.2 := Nat.cast_nonneg _
  have hu : 0 ≤ (farB k : ℝ) + ((r.2.1+1 : ℕ) : ℝ) / 128 :=
    add_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (by norm_num))
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hs hn) log2_lt_hi.le hlog (mul_nonneg hn hu)

end Sarkozy.RecordInduction.ChargeIntervals.Fixed
