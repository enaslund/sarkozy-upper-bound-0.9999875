module

public import Supplement.SelectedCellArithmetic
public import Supplement.SelectedCellPiece

/-! Compose the certified intervals for consecutive cells on the original
middle partition. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.StagePrice.Cells
open Finset ChargeIntervals.Fixed Sarkozy.PaperNumbers Sarkozy.Misc Sarkozy.PartV

private theorem endpoints : ∀ k : Fin 5, logChecks (grid k).logX (grid k).x = true ∧
    logChecks (grid k).logY (grid k).y = true := by decide +kernel

noncomputable def siteTerm (k : Fin 5) (three : Bool) (j : ℕ) : ℝ :=
  let Q := paperPiece (piece k)
  let g := cellG (anchor:ℝ) Q.x Q.nc
  term three (Real.log (Q.x j)) (Real.log (Q.x (j+1))) (cellPi (anchor:ℝ) Q.x Q.nc j) (g j)
    (UpperPrice.cellJump g j) (2411/(5000000*Real.log (Q.x 0)))

theorem site_sound (k : Fin 5) (b : Bool) (j : ℕ) : Fits (cell (grid k) b j) (siteTerm k b j) := by
  let G := grid k
  let Q := paperPiece (piece k)
  let u := fun j => Real.log (Q.x j)
  let g := cellG (anchor:ℝ) Q.x Q.nc
  obtain ⟨hX,hY,-⟩ := grid_spec k
  have hl := checkedLog G.logX G.x (Nat.zero_lt_one.trans hX) (endpoints k).1
  have hr := checkedLog G.logY G.y ((Nat.zero_lt_one.trans hX).trans hY) (endpoints k).2
  have hn : Fits (pt G.n) (G.n:ℝ) := by simpa using fits_point (G.n:ℚ)
  have hw := fits_quotient (fits_minus hr hl) hn
  have hc (t : ℕ) : Fits (coord G t) (u t) := by
    rw [show u t = _ from piece_log_coord k t]
    exact fits_plus hl (fits_times (by simpa using fits_point (t:ℚ)) hw)
  have width : Fits (step G) (u (j+1)-u j) := by
    have h : u (j+1)-u j = (Real.log G.y-Real.log G.x)/G.n := by
      rw [show u (j+1) = _ from piece_log_coord k _, show u j = _ from piece_log_coord k _]
      push_cast
      ring
    rw [h]; exact hw
  have hp (t : ℕ) : Fits (pricePair (coord G (t+1))).1 (cellPi (anchor:ℝ) Q.x Q.nc t) ∧
      Fits (pricePair (coord G (t+1))).2 (g t) := by
    have h := price_sound (hc (t+1))
    have he : Q.nc t = ⌊570/u (t+1)⌋₊ := by
      change (paperPiece (piece k)).nc t = ⌊570/Real.log ((paperPiece (piece k)).x (t+1))⌋₊
      rw [(piece_grid k).2.1,(piece_grid k).2.2]; rfl
    simpa only [g, cellG, cellPi, he, u] using h
  have hprev : Fits (if j=0 then pt 0 else (pricePair (coord G j)).2) (if j=0 then 0 else g (j-1)) := by
    cases j with
    | zero => simpa using fits_point 0
    | succ j => simpa using (hp j).2
  have herr := fits_quotient (fits_point (2411/5000000)) hl
  have he : Fits (div (pt (2411/5000000)) (logBox G.logX)) (2411/(5000000*u 0)) := by
    rw [show u 0 = Real.log G.x by simpa only [Nat.cast_zero,zero_mul,add_zero] using piece_log_coord k 0]
    simpa only [Rat.cast_div,Rat.cast_ofNat,div_div] using herr
  exact cell_sound G j b _ _ _ _ _ _ (hc j) (hc (j+1)) width (hp j).1 (hp j).2 hprev he

private theorem segment_sound (k : Fin 5) (b : Bool) (s n : ℕ) :
    Fits (segment (grid k) b s n) (∑ j ∈ range n, siteTerm k b (s+j)) := by
  induction n with
  | zero => simpa [segment] using fits_point 0
  | succ n ih => rw [sum_range_succ]; exact fits_plus ih (site_sound k b _)

abbrev Row := ℕ × ℕ × ℕ × ℕ
def lengthOf (xs : List Row) := (xs.map fun t => t.2.1).sum
def numerator (b : Bool) (xs : List Row) := (xs.map fun t => if b then t.2.2.2 else t.2.2.1).sum

def consecutive (s : ℕ) : List Row → Bool
  | [] => true
  | t::xs => (t.1 == s) && consecutive (s+t.2.1) xs

theorem checked_sum (k : Fin 5) (b : Bool) (xs : List Row) (s : ℕ) (hc : consecutive s xs = true)
    (h : xs.all (checkSegment (grid k)) = true) :
    ∑ j ∈ range (lengthOf xs), siteTerm k b (s+j) ≤ (numerator b xs:ℝ)/10^72 := by
  induction xs generalizing s with
  | nil => simp [lengthOf,numerator]
  | cons t xs ih =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hc
    have he : t.1 = s := beq_iff_eq.mp h1
    rw [List.all_cons] at h
    obtain ⟨ht,hx⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp ht
    have hb : ∑ j ∈ range t.2.1, siteTerm k b (s+j) ≤
        ((if b then t.2.2.2 else t.2.2.1 : ℕ):ℝ)/10^72 := by
      subst s
      cases b
      · simpa using of_below (segment_sound k false t.1 t.2.1) h₀
      · simpa using of_below (segment_sound k true t.1 t.2.1) h₁
    have H := add_le_add hb (ih (s+t.2.1) h2 hx)
    simpa only [lengthOf,numerator,List.map_cons,List.sum_cons,sum_range_add,
      Nat.add_assoc,Nat.cast_add,add_div] using H

end Sarkozy.RecordInduction.Selected.StagePrice.Cells
