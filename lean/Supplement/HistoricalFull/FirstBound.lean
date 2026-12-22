module

public import Supplement.HistoricalFull.Physical

/-! Convert three independently checked integer ceilings at the first historical
anchor into a bound for the signed nonstar polynomial at every larger prime. -/

@[expose] public section

namespace Sarkozy.HistoricalFull

open Finset F3Kernel UpperCapsPaper HistoricalForest ExtractionK
open Supplement.AnchorPrice

def deg8Count : Cut → ℕ | .ll20 => 12 | .ll22 => 0
def deg10Count : Cut → ℕ | .ll20 => 24 | .ll22 => 36

def firstEntry (row caps : List ℕ) (k : ℕ) : HistoricalSums.Entry :=
  ⟨2^47, k, row.getD (2*(k-2)) 0, row.getD (2*(k-2)+1) 0, caps.getD (k-2) 0, 1⟩

theorem first_row_bound (c : Cut) (row caps : List ℕ) {p : ℕ} (hp : (2:ℝ)^47 ≤ p)
    (hc : ∀ t : Fin 3, HistoricalSums.priceCheck (deg8Count c) (deg10Count c)
      (firstEntry row caps (2+t.val)) = true) :
    HistoricalApplied.rowPolynomial c.graph (2^47) (Real.sqrt p)⁻¹ row ≤
    ∑ k ∈ ({2,3,4} : Finset ℕ), (caps.getD (k-2) 0 : ℝ) * (1/11863283:ℝ)^k := by
  have hroot : (11863283 : ℝ) ≤ Real.sqrt (p : ℝ) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr ((by norm_num : (11863283 : ℝ)^2 ≤ 2^47).trans hp)
  have hinv : (Real.sqrt (p : ℝ))⁻¹ ≤ 1/11863283 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hroot
  apply sum_le_sum
  intro k hk
  apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hinv k) (by positivity) (by positivity)
  have hbin : k = 2 ∨ k = 3 ∨ k = 4 := by simpa only [mem_insert, mem_singleton] using hk
  have he := HistoricalSums.priceCheck_sound (hc ⟨k-2, by omega⟩)
  simp only [show 2+(k-2) = k by omega] at he
  let e := firstEntry row caps k
  have ha : (e.anchor : ℝ) = (2:ℝ)^47 := by change ((2^47 : ℕ) : ℝ) = _; norm_num
  have hpos : 0 < (e.anchor : ℝ) := ha ▸ by positivity
  have hx : HistoricalSums.coefficient (deg8Count c) (deg10Count c) e =
      dyadicPrice k e.evenSum e.oddSum * completionFactor c.graph ((2:ℝ)^47) 36 k := by
    cases c
    · rw [show deg8Count .ll20 = 12 by rfl, show deg10Count .ll20 = 24 by rfl,
        historical_price_graph20 e hpos, ha]
      exact mul_div_assoc _ _ _
    · rw [show deg8Count .ll22 = 0 by rfl, show deg10Count .ll22 = 36 by rfl,
        historical_price_graph22 e hpos, ha]
      exact mul_div_assoc _ _ _
  change dyadicPrice k e.evenSum e.oddSum * completionFactor c.graph ((2:ℝ)^47) 36 k ≤ _
  rw [← hx]
  simpa only [e, firstEntry, Nat.cast_one, div_one] using he

end Sarkozy.HistoricalFull
