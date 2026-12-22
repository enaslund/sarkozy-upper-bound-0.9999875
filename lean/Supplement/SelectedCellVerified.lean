module

public import Supplement.SelectedChargePartitionAnchor
public import Supplement.SelectedCellSum
public import Supplement.SelectedCellCheck0
public import Supplement.SelectedCellCheck1
public import Supplement.SelectedCellCheck2
public import Supplement.SelectedCellCheck3
public import Supplement.SelectedCellCheck4

/-! All 1,950 geometric cells at the charge anchor, including the part of
the mixed piece above the greedy-prime threshold. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.StagePrice.Cells
open Finset Sarkozy.PaperNumbers Sarkozy.Misc

def blocks : Fin 5 → List Row := ![rows0,rows1,rows2,rows3,rows4]

private theorem all_checked (k : Fin 5) : (blocks k).all (checkSegment (grid k)) = true := by
  fin_cases k
  · exact checks0
  · exact checks1
  · exact checks2
  · exact checks3
  · exact checks4

private theorem cover_checks : ∀ k : Fin 5, consecutive 0 (blocks k) = true ∧ lengthOf (blocks k) = (grid k).n := by
  decide +kernel

private theorem totals : ∀ k : Fin 5,
    (numerator false (blocks k) : ℚ)/10^72 + histogramPrice (piece k) 2 ≤ cap2 (piece k) ∧
    (numerator true (blocks k) : ℚ)/10^72 + histogramPrice (piece k) 3 ≤ cap3 (piece k) := by
  decide +kernel

private theorem site_le (k : Fin 5) (three : Bool) :
    let Q := paperPiece (piece k)
    cellBound Q (anchor:ℝ) (if three then 3/2 else 1) (2411/(5000000*Real.log (Q.x 0))) ≤
      (numerator three (blocks k):ℝ)/10^72 := by
  intro Q
  have hs := checked_sum k three (blocks k) 0 (cover_checks k).1 (all_checked k)
  simp only [Nat.zero_add,(cover_checks k).2,← (piece_grid k).1] at hs
  apply (cellBound_le_terms Q three (by change 0 < (paperPiece (piece k)).n; rw [(piece_grid k).1]; exact (grid_spec k).2.2)
    (piece_one_lt k 0) (fun j _ => piece_strict k j) (fun j _ => piece_ratio k j)).trans hs

/-- Both selected-anchor inequalities on all five analytic pieces. -/
theorem certified : AnchorCellChecks := by
  intro i hi
  obtain ⟨k,rfl⟩ : ∃ k : Fin 5, i = piece k :=
    ⟨⟨i.val-28, by omega⟩, Fin.ext (by change i.val = 28+(i.val-28); omega)⟩
  have ⟨h₂,h₃⟩ := totals k
  constructor
  · apply (site_le k false).trans
    have h := (Rat.cast_le (K := ℝ)).mpr (le_sub_iff_add_le.mpr h₂)
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat] using h
  · apply (site_le k true).trans
    have h := (Rat.cast_le (K := ℝ)).mpr (le_sub_iff_add_le.mpr h₃)
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat] using h

end Sarkozy.RecordInduction.Selected.StagePrice.Cells
