module
public import Supplement.FarBandFastSound
public import Supplement.FarBandKernel

/-! A piece ceiling can be certified directly by signed intervals or by the
equivalent nonnegative integer endpoint calculation. Both bound the same real sum. -/

@[expose] public section
namespace Sarkozy.RecordInduction.ChargeIntervals.Fixed

open Sarkozy.UpperComparison

private theorem checked_cap_generic {M N cap : ℕ} (hm : (0:ℝ) < M) (hn : (0:ℝ) < N)
    {v : Option ℕ} {x : ℝ} (sound : ∀ u, v = some u → x ≤ (u:ℝ)/M)
    (h : v.any (fun u => decide (u*N ≤ cap*M)) = true) : x ≤ (cap:ℝ)/N := by
  cases v with
  | none => cases h
  | some u =>
    have hu : u*N ≤ cap*M := of_decide_eq_true h
    apply (sound u rfl).trans
    apply (div_le_div_iff₀ hm hn).mpr
    simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hu

set_option exponentiation.threshold 500 in
private theorem grid_real_pos : (0:ℝ) < grid := Nat.cast_pos.mpr (Nat.two_pow_pos 400)
private theorem units_real_pos : (0:ℝ) < farUnits := by
  apply Nat.cast_pos.mpr
  exact Nat.pow_pos (by decide : 0 < 10)

attribute [local irreducible] grid farUnits Fast.block farBlock

theorem cap_of_checked_upper {v : Option ℕ} {x : ℝ} (cap : ℕ)
    (sound : ∀ u, v = some u → x ≤ (u:ℝ)/grid)
    (h : v.any (fun u => decide (u*farUnits ≤ cap*grid)) = true) : x ≤ (cap:ℝ)/farUnits :=
  checked_cap_generic grid_real_pos units_real_pos sound h

theorem block_le_cap {b prev n d start len cap : ℕ} {x : ℝ}
    (h : (Fast.block b prev n d start len).any (fun u => decide (u * farUnits ≤ cap * grid)) = true)
    (hx : Fits (farBlock b prev n d start len) x) : x ≤ (cap : ℝ)/farUnits :=
  cap_of_checked_upper cap (fun _ hu => Fast.le_block_upper hx hu) h

/-- The subtotal price represented by a piece, for each of its five degrees. -/
def BoundedPiece (b : ℕ) (p : FarPiece) : Prop :=
  ∀ d ∈ upperDegrees, ∀ x : ℝ, Fits (farBlock b p.previous p.card d p.start p.len) x →
    x ≤ (p.cap d : ℝ)/farUnits

theorem boundedPiece_of_signed {b : ℕ} {p : FarPiece} (h : farPriceOK b p = true) :
    BoundedPiece b p := by
  intro d hd x hx
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hd
  have hf := List.all_eq_true.mp h (d-3) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hlo] at hf
  simpa only [Rat.cast_div, Rat.cast_natCast] using of_below hx hf

theorem boundedPiece_of_fast {b : ℕ} {p : FarPiece} (h : fastPriceOK b p = true) :
    BoundedPiece b p := by
  intro d hd x hx
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hd
  have hf := List.all_eq_true.mp h (d-3) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hlo] at hf
  exact block_le_cap hf hx

end Sarkozy.RecordInduction.ChargeIntervals.Fixed
