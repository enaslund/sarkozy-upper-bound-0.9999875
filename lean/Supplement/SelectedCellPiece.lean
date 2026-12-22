module

public import Supplement.SelectedCellPlan
public import Sarkozy.AnalyticCells.Logs

/-! The five geometric grids are the last five pieces of the selected prime
partition. Their logarithmic coordinates have constant positive spacing. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.StagePrice.Cells

open Sarkozy.AnalyticCells Sarkozy.PaperNumbers Sarkozy.PartV

def piece (k : Fin 5) : Fin 33 := ⟨28+k.val, by omega⟩

theorem grid_spec : ∀ k : Fin 5, 1 < (grid k).x ∧ (grid k).x < (grid k).y ∧ 0 < (grid k).n := by
  decide +kernel

private theorem grid_width : ∀ k : Fin 5, (grid k).y ≤ (grid k).x^2 := by decide +kernel

theorem piece_grid (k : Fin 5) :
    (paperPiece (piece k)).n = (grid k).n ∧
    (paperPiece (piece k)).x = cellPoint (grid k).x (grid k).y (grid k).n ∧
    (paperPiece (piece k)).nc = cellCard 570 (grid k).x (grid k).y (grid k).n := by
  have hstop : ∀ z : Fin 5, XCh < pieceStop (piece z) := by decide +kernel
  have hx : ∀ z : Fin 5, max (pieceStart (piece z)) XCh = (grid z).x := by decide +kernel
  have hy : ∀ z : Fin 5, pieceStop (piece z) = (grid z).y := by decide +kernel
  have hn : cellCount (cellStart (piece k)) (pieceStop (piece k)) = (grid k).n := by
    fin_cases k
    · exact cellCount_28
    · exact cellCount_29
    · exact cellCount_30
    · exact cellCount_31
    · exact cellCount_32
  have hx' : cellStart (piece k) = ((grid k).x : ℝ) := by
    unfold cellStart
    exact_mod_cast hx k
  simpa only [hx', hy k] using paperPiece_fields (piece k) (hstop k) hn

theorem piece_log_coord (k : Fin 5) (j : ℕ) :
    Real.log ((paperPiece (piece k)).x j) =
      Real.log ((grid k).x:ℝ) + (j:ℝ) *
        ((Real.log ((grid k).y:ℝ) - Real.log ((grid k).x:ℝ)) / (grid k).n) := by
  obtain ⟨hx, hxy, _⟩ := grid_spec k
  rw [(piece_grid k).2.1, log_cellPoint (by exact_mod_cast (Nat.zero_lt_one.trans hx))
    (by exact_mod_cast (Nat.zero_lt_one.trans (hx.trans hxy)))]
  ring

private theorem piece_pos (k : Fin 5) (j : ℕ) : 0 < (paperPiece (piece k)).x j := by
  obtain ⟨hx, hxy, _⟩ := grid_spec k
  have hX : (0:ℝ) < (grid k).x := by exact_mod_cast Nat.zero_lt_one.trans hx
  have hY : (0:ℝ) < (grid k).y := by exact_mod_cast Nat.zero_lt_one.trans (hx.trans hxy)
  rw [(piece_grid k).2.1]
  exact mul_pos (Real.rpow_pos_of_pos hX _) (Real.rpow_pos_of_pos hY _)

theorem grid_spacing (k : Fin 5) :
    0 < (Real.log ((grid k).y:ℝ)-Real.log ((grid k).x:ℝ))/(grid k).n ∧
    (Real.log ((grid k).y:ℝ)-Real.log ((grid k).x:ℝ))/(grid k).n ≤ Real.log ((grid k).x:ℝ) := by
  obtain ⟨hx, hxy, hn⟩ := grid_spec k
  have hX : (1:ℝ) < (grid k).x := by exact_mod_cast hx
  have hXY : ((grid k).x:ℝ) < (grid k).y := by exact_mod_cast hxy
  have hN : (1:ℝ) ≤ (grid k).n := by exact_mod_cast hn
  have hN' : (0:ℝ) < (grid k).n := zero_lt_one.trans_le hN
  have hY : (0:ℝ) < (grid k).y := zero_lt_one.trans (hX.trans hXY)
  have hpow : ((grid k).y:ℝ) ≤ ((grid k).x:ℝ)^2 := by exact_mod_cast grid_width k
  have hlog := Real.log_le_log hY hpow
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  refine ⟨div_pos (sub_pos.mpr (Real.log_lt_log (zero_lt_one.trans hX) hXY)) hN', ?_⟩
  exact (div_le_div_of_nonneg_right (by linarith only [hlog]) hN'.le).trans
    (div_le_self (Real.log_pos hX).le hN)

theorem piece_one_lt (k : Fin 5) (j : ℕ) : 1 < (paperPiece (piece k)).x j := by
  have hx : (1:ℝ) < (grid k).x := by exact_mod_cast (grid_spec k).1
  apply (Real.log_lt_log_iff zero_lt_one (piece_pos k j)).mp
  rw [Real.log_one, piece_log_coord]
  exact add_pos_of_pos_of_nonneg (Real.log_pos hx) (mul_nonneg (Nat.cast_nonneg _) (grid_spacing k).1.le)

theorem piece_strict (k : Fin 5) (j : ℕ) :
    (paperPiece (piece k)).x j < (paperPiece (piece k)).x (j+1) := by
  apply (Real.log_lt_log_iff (piece_pos k j) (piece_pos k (j+1))).mp
  rw [piece_log_coord, piece_log_coord, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  linarith only [(grid_spacing k).1]

theorem piece_ratio (k : Fin 5) (j : ℕ) :
    (Real.log ((paperPiece (piece k)).x (j+1)) - Real.log ((paperPiece (piece k)).x j)) /
    Real.log ((paperPiece (piece k)).x (j+1)) ≤ 1/2 := by
  rw [div_le_iff₀ (Real.log_pos (piece_one_lt k (j+1))), piece_log_coord k (j+1),
    piece_log_coord, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  obtain ⟨hpos, hstep⟩ := grid_spacing k
  linarith only [hstep, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hpos.le]

end Sarkozy.RecordInduction.Selected.StagePrice.Cells
