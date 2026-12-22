module

public import Supplement.PhysicalMatchingCharges

/-! Every block of the first middle piece contains at most 33 primes.
Its log budget for repricing from the anchor is at most 561. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.StagePrice
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PaperNumbers Sarkozy.CancellationSteps
  Sarkozy.BlockSpecPaper Sarkozy.BlockAdapter Sarkozy.MainTarget
open ChargeIntervals.Fixed

set_option exponentiation.threshold 1024 in
private theorem log_interval {p : ℕ} (h₁ : 19951586 ≤ p) (h₂ : p ≤ 21757358) :
    84/5 ≤ Real.log p ∧ Real.log p ≤ 17 := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 19951586) h₁)
  have h₁' : Real.exp ((84/5:ℚ):ℝ) ≤ ((19951586:ℚ):ℝ) :=
    of_below (fits_exp (fits_point (84/5))) (by decide +kernel)
  have h₂' : ((21757358:ℚ):ℝ) ≤ Real.exp ((17:ℚ):ℝ) :=
    of_above (fits_exp (fits_point 17)) (by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h₁' h₂'
  exact ⟨(Real.le_log_iff_exp_le hp).mpr (h₁'.trans (by exact_mod_cast h₁)),
    (Real.log_le_iff_le_exp hp).mpr ((show (p:ℝ) ≤ 21757358 by exact_mod_cast h₂).trans h₂')⟩

theorem firstPiece_log_budget (b : Blk) (hs : blockSite b = .inl 0) :
    ∑ j, Real.log (primes b j:ℝ) ≤ 561 := by
  let J := Coord recordedBandRule b
  have bounds (j : J) : 84/5 ≤ Real.log (primes b j:ℝ) ∧ Real.log (primes b j:ℝ) ≤ 17 := by
    obtain ⟨lo,hi⟩ := blockPrimes_mem_piece hs j
    exact log_interval lo hi.le
  have low := sum_le_sum (s := (univ : Finset J)) (fun j _ => (bounds j).1)
  have high := sum_le_sum (s := (univ : Finset J)) (fun j _ => (bounds j).2)
  simp only [sum_const, card_univ, nsmul_eq_mul] at low high
  have budget : ∑ j, Real.log (primes b j:ℝ) ≤ 570 :=
    middleBudget_real ▸ (paperCell_budget b).1 0 hs
  have hcard : Fintype.card J ≤ 33 := by
    by_contra! h
    have h' : (34:ℝ) ≤ Fintype.card J := by exact_mod_cast h
    linarith [low.trans budget]
  have hc : (Fintype.card J:ℝ) ≤ 33 := by exact_mod_cast hcard
  exact high.trans ((mul_le_mul_of_nonneg_right hc (by norm_num : (0:ℝ) ≤ 17)).trans_eq (by norm_num))

def comparisonReprice (i : Fin 33) : ℚ := if i = 0 then 1.019747026 else reprice

private theorem selection_reprice (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i) :
    UpperPrice.selection b ≤ (comparisonReprice i:ℝ) *
      paperSelAt (paperAtomMap (paperBlockOf paperCell)) (anchor:ℝ) (.inr b) := by
  by_cases h : i = 0
  · subst i
    rw [UpperPrice.selection, sel_exp, sel_exp]
    let x := ∑ j, Real.log (primes b j : ℝ)
    have hx : x ≤ 561 := firstPiece_log_budget b hs
    have hd : 0 ≤ 2*(decay-(anchor:ℝ)) := by norm_num [decay,anchor]
    have bound : Real.exp ((2*(1814179/2000000000-anchor)*561:ℚ):ℝ) ≤ ((1.019747026:ℚ):ℝ) :=
      of_below (fits_exp (fits_point _)) (by decide +kernel)
    have he : Real.exp (2*(decay-(anchor:ℝ))*561) ≤ (comparisonReprice 0:ℝ) := by
      simpa only [decay, comparisonReprice, ite_true, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] using bound
    change Real.exp (2*decay*x) ≤ (comparisonReprice 0:ℝ)*Real.exp (2*(anchor:ℝ)*x)
    rw [show 2*decay*x = 2*(decay-(anchor:ℝ))*x + 2*(anchor:ℝ)*x by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hd)).trans he)
      (Real.exp_pos _).le
  · simpa only [UpperPrice.selection, comparisonReprice, ite_eq_right h] using select_le b i hs reprice_le

theorem comparisonReprice_nonneg (i : Fin 33) : 0 ≤ (comparisonReprice i:ℝ) := by
  unfold comparisonReprice
  split <;> norm_num [reprice]

theorem comparison_charge (d : ℕ) (i : Fin 33) :
    StageCharges.charge d i ≤ (StagePrice.normalize i:ℝ)*(comparisonReprice i:ℝ)*base (anchor:ℝ) d i := by
  unfold StageCharges.charge base blockCharge
  rw [mul_sum]
  apply sum_le_sum
  intro b hb
  have hs := (mem_filter.mp hb).2
  have hn : 0 ≤ (StagePrice.normalize i:ℝ) := by exact_mod_cast (pieceChecks i).2.2.2.2.1
  have hx0 : 0 ≤ UpperPrice.selection b := Repair.selection_nonneg 0 (.inl (.inr b))
  have hx := mul_le_mul (normalizer_le b i hs) (selection_reprice b i hs) hx0 hn
  change _ ≤ (StagePrice.normalize i:ℝ)*(comparisonReprice i:ℝ)*
    (BlockSpecPaper.blockScale b^d*paperSelAt (paperAtomMap (paperBlockOf paperCell)) (anchor:ℝ) (.inr b))
  exact (mul_le_mul_of_nonneg_left hx (pow_nonneg (blockScale_pos b).le d)).trans_eq (by ring)

end Sarkozy.RecordInduction.Selected.StagePrice
