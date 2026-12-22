module

public import Sarkozy.NormBoundsPaper3.EsPaper

/-! Specialize the monotone one-prime symmetric matching estimate from §21
to a price above the rational piece majorant. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
open Sarkozy.PartV Sarkozy.NormBoundsPaper3

/-- The prime orthogonal estimate at any price majorizing the rational
bound for its middle piece. -/
theorem eOrthPrime_of_piece (hEO : EOrthPaperInput) (i : Fin 33) (p : ℕ) [Fact p.Prime]
    (h3 : p % 4 = 3) (hp : pieceStart i ≤ p) {c : ℝ}
    (hG : (GuQ (1 / (pieceStart i:ℚ)) (1 / (kSq i:ℚ)) : ℝ) ≤ c) :
    EOrthPrime p (c * (1 / Real.sqrt p)) := by
  have hX : (19951586 : ℕ) ≤ pieceStart i := pieceStart_ge_Q3 i
  have hp20 : 2 ^ 20 ≤ p := le_trans (by norm_num) (hX.trans hp)
  refine (hEO p h3 hp20).mono ?_
  obtain ⟨hk1, hk2⟩ := kSq_facts i
  have hXr : (19951586 : ℝ) ≤ pieceStart i := by exact_mod_cast hX
  have hpr : (pieceStart i : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hss : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
  have hk1r : (1 : ℝ) ≤ kSq i := by exact_mod_cast hk1
  have hk2r : (kSq i : ℝ) * kSq i ≤ pieceStart i := by exact_mod_cast hk2
  -- `q = 1/p ≤ 1/X`, `r = p^{-1/2} ≤ 1/k`
  have hqQ : 1 / (p : ℝ) ≤ ((1 / (pieceStart i : ℚ) : ℚ) : ℝ) := by
    push_cast
    exact one_div_le_one_div_of_le (by linarith) hpr
  have hQ : ((1 / (pieceStart i : ℚ) : ℚ) : ℝ) ≤ 1 / 10 ^ 6 := by
    push_cast
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hrR : 1 / Real.sqrt p ≤ ((1 / (kSq i : ℚ) : ℚ) : ℝ) := by
    push_cast
    refine one_div_le_one_div_of_le (by linarith) ?_
    have hk0 : (0 : ℝ) ≤ kSq i := by linarith
    calc (kSq i : ℝ) = Real.sqrt ((kSq i : ℝ) * kSq i) := (Real.sqrt_mul_self hk0).symm
      _ ≤ Real.sqrt p := Real.sqrt_le_sqrt (hk2r.trans hpr)
  have hrq : 1 / Real.sqrt p * (1 / Real.sqrt p) = 1 / (p : ℝ) := by
    rw [one_div_mul_one_div, hss]
  have hle := sEpaper_le (one_div_pos.mpr hp0) hqQ hQ (one_div_pos.mpr hsp) hrR hrq
  calc sEpaper (1 / (p : ℝ)) (1 / Real.sqrt p) ≤
        1 / Real.sqrt p * ((GuQ (1 / (pieceStart i : ℚ)) (1 / (kSq i : ℚ)) : ℚ) : ℝ) := hle
    _ ≤ 1 / Real.sqrt p * c :=
        mul_le_mul_of_nonneg_left hG (one_div_pos.mpr hsp).le
    _ = c * (1 / Real.sqrt p) := by ring

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
