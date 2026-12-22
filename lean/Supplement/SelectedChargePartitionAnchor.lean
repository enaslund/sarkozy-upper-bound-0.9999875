module

public import Supplement.SelectedChargePartition
public import Supplement.SelectedStageRepricing

/-! Anchor charges on the actual greedy and geometric partitions of the
published middle pieces. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.StagePrice

open Sarkozy.PaperNumbers Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockSpecPaper

/-- The ten geometric cell inequalities remaining above the BMOR threshold.
The allowance on the mixed piece has its greedy contribution deducted. -/
def AnchorCellChecks : Prop :=
  ∀ i : Fin 33, 28 ≤ i.val →
    (Misc.cellBound (paperPiece i) (anchor:ℝ) 1 (2411/(5000000*Real.log ((paperPiece i).x 0))) ≤
       ((cap2 i - histogramPrice i 2 : ℚ):ℝ)) ∧
    (Misc.cellBound (paperPiece i) (anchor:ℝ) (3/2) (2411/(5000000*Real.log ((paperPiece i).x 0))) ≤
       ((cap3 i - histogramPrice i 3 : ℚ):ℝ))

private theorem low_base {i : Fin 33} (hi : i.val < 28) {d : ℕ} (hd : d=2 ∨ d=3) :
    base (anchor:ℝ) d i ≤ pieceBound (anchor:ℝ) d i := by
  have hstop := pieceStop_le_XCh i hi
  have hzero : (paperPiece i).n = 0 := by
    simp only [paperPiece,cellNum,show ¬ XCh < pieceStop i by omega,↓reduceIte]
  have ha : (0:ℝ) ≤ anchor := by norm_num [anchor]
  have hd' : d=2 ∨ d=3 ∨ d=4 := hd.imp_right Or.inl
  apply (blockCharge_le_pieceCharge (U := recordedBandRule) i ha d).trans
  exact Misc.piece_charge_le binU binU_le (paperPiece i) (paperPiece_partsOK i)
    (paperPiece_cellsOK i) ha hd' (fun hn => by omega)

/-- On pieces 0–27 the actual two degree charges follow from the greedy
histogram alone. These pieces contain no analytic cells. -/
theorem low_anchor_charges (hH : HistogramClaim) (i : Fin 33) (hi : i.val < 28) :
    base (anchor:ℝ) 2 i ≤ (cap2 i:ℝ) ∧ base (anchor:ℝ) 3 i ≤ (cap3 i:ℝ) := by
  obtain ⟨h2,h3⟩ := exactPiece_caps hH i hi
  exact ⟨(low_base hi (Or.inl rfl)).trans h2, (low_base hi (Or.inr rfl)).trans h3⟩

/-- The physical partition charges from the real-prime histogram, BMOR, and
the selected-anchor geometric cell calculations. -/
theorem anchorCharges_of_partition (hB : Target.BMOR) (hH : HistogramClaim)
    (hC : AnchorCellChecks) : AnchorCharges := by
  have hb (i : Fin 33) (d : ℕ) (hd : d=2 ∨ d=3) :
      base (anchor:ℝ) d i ≤ pieceBound (anchor:ℝ) d i :=
    blockCharge_le_pieceBound hB i (by norm_num [anchor]) (hd.imp_right Or.inl)
  have per (i : Fin 33) : base (anchor:ℝ) 2 i ≤ (cap2 i:ℝ) ∧ base (anchor:ℝ) 3 i ≤ (cap3 i:ℝ) := by
    by_cases hi : i.val < 28
    · exact low_anchor_charges hH i hi
    obtain ⟨hc2,hc3⟩ := hC i (by omega)
    rw [Rat.cast_sub] at hc2 hc3
    constructor
    · apply (hb i 2 (Or.inl rfl)).trans
      unfold pieceBound
      norm_num only [Nat.cast_ofNat,div_self (by norm_num : (2:ℝ) ≠ 0)]
      linarith [exactPart_le_histogramPrice hH i (Or.inl rfl : 2=2 ∨ 2=3)]
    · apply (hb i 3 (Or.inr rfl)).trans
      unfold pieceBound
      norm_num only [Nat.cast_ofNat]
      linarith [exactPart_le_histogramPrice hH i (Or.inr rfl : 3=2 ∨ 3=3)]
  exact ⟨fun i => (per i).1,fun i => (per i).2⟩

end Sarkozy.RecordInduction.Selected.StagePrice
