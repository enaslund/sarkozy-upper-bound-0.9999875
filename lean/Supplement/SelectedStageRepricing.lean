module

public import Supplement.SelectedStageCharges
public import Supplement.SelectedStageCoefficients
public import Sarkozy.PaperNumbers.Charge

/-! Reprice the selected, normalized middle-block charges from the anchor,
using the actual prime support of each block and its logarithmic budget. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.StagePrice

open Finset Sarkozy.PartV Sarkozy.PaperNumbers Sarkozy.PartVLaws Sarkozy.MiddleRecords
  Sarkozy.CancellationSteps Sarkozy.BlockSpecPaper Sarkozy.MainTarget Sarkozy.FirstStagePaper
  Sarkozy.RecordExpansion Sarkozy.BlockAdapter Sarkozy.PartVRecords
open CompletionData

local notation "mapB" => paperBlockOf paperCell
local notation "sel" => paperSelAt (paperAtomMap mapB)

noncomputable def base (a : ℝ) (d : ℕ) (i : Fin 33) : ℝ :=
  blockCharge (fun b : Blk => sel a (.inr b)) d i

structure AnchorCharges : Prop where
  two : ∀ i, base (anchor : ℝ) 2 i ≤ (cap2 i : ℝ)
  three : ∀ i, base (anchor : ℝ) 3 i ≤ (cap3 i : ℝ)

theorem sel_exp (a : ℝ) (b : Blk) :
    sel a (.inr b) = Real.exp (2*a*∑ j, Real.log (primes b j : ℝ)) := by
  trans ∏ j : Coord recordedBandRule b, (j.1.1 : ℝ) ^ (2*a)
  · exact paperSelAt_block (U := recordedBandRule) a b
  rw [mul_sum, Real.exp_sum]
  apply prod_congr rfl
  intro j _
  have hj : primes b j = j.1.1 := (coord_facts (U := recordedBandRule) b j).1
  have hp : 0 < (primes b j : ℝ) := by
    rw [hj]
    exact_mod_cast (coord_facts (U := recordedBandRule) b j).2.1.1.pos
  rw [← hj, Real.rpow_def_of_pos hp, mul_comm]

theorem select_le (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i)
    (ht : Real.exp (2*(decay-(anchor:ℝ))*570) ≤ (reprice:ℝ)) :
    sel decay (.inr b) ≤ (reprice:ℝ) * sel (anchor:ℝ) (.inr b) := by
  let q := ∑ j, Real.log (primes b j : ℝ)
  have hq : q ≤ 570 := middleBudget_real ▸ (paperCell_budget b).1 i hs
  have hd : 0 ≤ 2*(decay-(anchor:ℝ)) := by norm_num [decay, anchor]
  have hx := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq hd)).trans ht
  rw [sel_exp, sel_exp]
  change Real.exp (2*decay*q) ≤ (reprice:ℝ)*Real.exp (2*(anchor:ℝ)*q)
  rw [show 2*decay*q = 2*(decay-(anchor:ℝ))*q + 2*(anchor:ℝ)*q by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le

private theorem mass_eq (i : Fin 33) (r : ℚ) :
    (mass i r : ℝ) = midPoly (pieceWeights i) (r:ℝ) := by
  rw [PartV.midPoly_eq]
  simp only [mass, Rat.cast_add, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_one]
  change 1 + (5*((record i).wD:ℝ)+((record i).vL:ℝ))*(r:ℝ) +
      (6*((record i).wR:ℝ)+5*((record i).vD:ℝ))*(r:ℝ)^2 +
      (2*((record i).wC:ℝ)+6*((record i).vR:ℝ))*(r:ℝ)^3 +
      2*((record i).vC:ℝ)*(r:ℝ)^4 = _
  unfold pieceWeights CompletionRecord.weights CompletionRecord.w CompletionRecord.v
  ring

private theorem mass_mono (W : MiddleWeights) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    midPoly W x ≤ midPoly W y := by
  unfold midPoly
  apply sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (W.w_nonneg t)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (W.v_nonneg t)

theorem normalizer_le (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i) :
    StageCharges.normalizer b ≤ (normalize i:ℝ) := by
  obtain ⟨hlo,_,hls,_,hn,hm,_,_⟩ := pieceChecks i
  have hl : 0 ≤ (radialLo i:ℝ) := by exact_mod_cast hlo
  have hn' : 0 ≤ (normalize i:ℝ) := by exact_mod_cast hn
  have hstop : (radialLo i:ℝ)^2 * pieceStop i ≤ 1 := by exact_mod_cast hls
  obtain ⟨j,hj⟩ := blockLeast_mem b
  have hp := (blockPrimes_mem_piece hs j).2
  rw [hj] at hp
  have hp' : (blockLeast b:ℝ) ≤ pieceStop i := by exact_mod_cast hp.le
  have hleast := blockLeast_pos b
  have hsq := blockScale_sq_mul b
  have hlr : (radialLo i:ℝ) ≤ BlockSpecPaper.blockScale b := by
    have hmul := (mul_le_mul_of_nonneg_left hp' (sq_nonneg (radialLo i:ℝ))).trans hstop
    rw [← hsq] at hmul
    have h2 := (mul_le_mul_iff_left₀ hleast).mp hmul
    exact (sq_le_sq₀ hl (blockScale_pos b).le).mp h2
  have hm' : 1 ≤ (normalize i : ℝ) * (mass i (radialLo i) : ℝ) := by exact_mod_cast hm
  rw [mass_eq] at hm'
  have hfull := hm'.trans (mul_le_mul_of_nonneg_left (mass_mono (pieceWeights i) hl hlr) hn')
  have hpos : 0 < midPoly (pieceWeights i) (BlockSpecPaper.blockScale b) :=
    zero_lt_one.trans_le (one_le_midPoly _ (blockScale_pos b).le)
  simp only [StageCharges.normalizer, hs]
  rw [inv_eq_one_div, div_le_iff₀ hpos]
  exact hfull

theorem charge_bound (d : ℕ) (i : Fin 33)
    (ht : Real.exp (2*(decay-(anchor:ℝ))*570) ≤ (reprice:ℝ)) :
    StageCharges.charge d i ≤ (normalize i:ℝ)*(reprice:ℝ)*base (anchor:ℝ) d i := by
  unfold StageCharges.charge base blockCharge
  rw [mul_sum]
  apply sum_le_sum
  intro b hb
  have hs := (mem_filter.mp hb).2
  have hn := normalizer_le b i hs
  have hx := select_le b i hs ht
  have hnorm : 0 ≤ (normalize i:ℝ) := by exact_mod_cast (pieceChecks i).2.2.2.2.1
  have hs0 : 0 ≤ sel decay (.inr b) := (sel_exp decay b) ▸ (Real.exp_pos _).le
  calc _ ≤ (BlockSpecPaper.blockScale b)^d * ((normalize i:ℝ)*((reprice:ℝ)*sel (anchor:ℝ) (.inr b))) :=
           mul_le_mul_of_nonneg_left (mul_le_mul hn hx hs0 hnorm) (pow_nonneg (blockScale_pos b).le _)
       _ = _ := by ring

private theorem sharp_le (i : Fin 33) : PartVRecords.knew (1/(pieceStart i:ℝ))
    (1/√(pieceStart i:ℝ)) ≤ (sharpConst i:ℝ) := by
  let X := (pieceStart i : ℝ)
  have hX : 36 < X := pieceStart_gt_36 i
  have hx : 0 < X := by linarith
  obtain ⟨_,hhi,_,hhi2,_,_,_,_⟩ := pieceChecks i
  have hh : 0 ≤ (radialHi i:ℝ) := by exact_mod_cast hhi.le
  have hh2 : 1 ≤ (radialHi i:ℝ)^2 * X := by
    dsimp only [X]
    exact_mod_cast hhi2
  have hroot := Real.sq_sqrt hx.le
  have hρ : 1/√X ≤ (radialHi i:ℝ) := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hx)]
    have hprod : 0 ≤ (radialHi i:ℝ)*√X := mul_nonneg hh (Real.sqrt_nonneg _)
    have hprod2 : 1 ≤ ((radialHi i:ℝ)*√X)^2 := by rwa [mul_pow, hroot]
    nlinarith
  have h3 : 0 ≤ 1-3*(1/X) := by rw [mul_one_div,sub_nonneg,div_le_one hx]; linarith
  have h2 : 0 ≤ 1-2*(1/X) := by rw [mul_one_div,sub_nonneg,div_le_one hx]; linarith
  unfold sharpConst knew
  push_cast
  change _ + (1/X)*(1/√X)/((1-3*(1/X))*(1-2*(1/X))) ≤ _ +
    (1/X)*(radialHi i:ℝ)/((1-3*(1/X))*(1-2*(1/X)))
  exact add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hρ (by positivity)) (mul_nonneg h3 h2)) _

private noncomputable def realSecond : Cost → Fin 33 → ℝ
  | .gram => StageCharges.gram2
  | .stage => StageCharges.p2
  | .sharpTag => 0
  | .variationTag => StageCharges.variation2

private noncomputable def realThird : Cost → Fin 33 → ℝ
  | .gram => StageCharges.gram3
  | .stage => StageCharges.p3
  | .sharpTag => StageCharges.sharp3
  | .variationTag => 0

private theorem coeff_le (k : Cost) (i : Fin 33) :
    realSecond k i ≤ (second i k:ℝ) ∧ realThird k i ≤ (third i k:ℝ) := by
  have hv : 0 ≤ ((record i).vD:ℝ) := (pieceWeights i).v_nonneg .D
  cases k <;> simp only [realSecond, realThird, second, third, StageCharges.gram2,
    StageCharges.gram3, StageCharges.p2, StageCharges.p3, StageCharges.sharp3,
    StageCharges.variation2, Pi.zero_apply, pieceWeights, pieceInputs, CompletionRecord.weights,
    CompletionRecord.w, CompletionRecord.v, CompletionRecord.inputs] <;> push_cast
  all_goals constructor
  all_goals first | exact le_rfl | (apply le_of_eq; ring; done) | skip
  have hs := mul_le_mul_of_nonneg_left (sharp_le i) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hv)
  linarith only [hs]

private theorem charge_nonneg (d : ℕ) (i : Fin 33) : 0 ≤ StageCharges.charge d i := by
  unfold StageCharges.charge blockCharge
  apply sum_nonneg
  intro b hb
  have hs := (mem_filter.mp hb).2
  have hn : 0 ≤ StageCharges.normalizer b := by
    simp only [StageCharges.normalizer, hs]
    exact inv_nonneg.mpr (zero_le_one.trans (one_le_midPoly _ (blockScale_pos b).le))
  have hs0 : 0 ≤ sel decay (.inr b) := (sel_exp decay b) ▸ (Real.exp_pos _).le
  exact mul_nonneg (pow_nonneg (blockScale_pos b).le _) (mul_nonneg hn hs0)

private theorem total_le (k : Cost) (A : AnchorCharges)
    (ht : Real.exp (2*(decay-(anchor:ℝ))*570) ≤ (reprice:ℝ)) :
    StageCharges.total (realSecond k) (realThird k) ≤ (ceiling k:ℝ) := by
  have ht0 : 0 ≤ (reprice:ℝ) := (Real.exp_pos _).le.trans ht
  have hsum : (reprice:ℝ)*(∑ i, (costTerm k i:ℝ)) ≤ (ceiling k:ℝ) := by exact_mod_cast costSum k
  apply le_trans _ hsum
  rw [StageCharges.total, mul_sum]
  apply sum_le_sum
  intro i _
  have hN : 0 ≤ (normalize i:ℝ) := by exact_mod_cast (pieceChecks i).2.2.2.2.1
  have h2 := (charge_bound 2 i ht).trans (mul_le_mul_of_nonneg_left (A.two i) (mul_nonneg hN ht0))
  have h3 := (charge_bound 3 i ht).trans (mul_le_mul_of_nonneg_left (A.three i) (mul_nonneg hN ht0))
  obtain ⟨hα,hβ⟩ := coeff_le k i
  obtain ⟨hα0,hβ0⟩ := coeff_nonneg k i
  have hn2 : 0 ≤ (second i k:ℝ) := by exact_mod_cast hα0
  have hn3 : 0 ≤ (third i k:ℝ) := by exact_mod_cast hβ0
  apply (add_le_add (mul_le_mul hα h2 (charge_nonneg _ _) hn2)
    (mul_le_mul hβ h3 (charge_nonneg _ _) hn3)).trans
  unfold costTerm
  push_cast
  apply le_of_eq
  ring

/-- The normalized prices on the selected physical partition, using the
per-piece upper bounds on the two anchor charges. -/
theorem physicalTotals (A : AnchorCharges)
    (ht : Real.exp (2*(decay-(anchor:ℝ))*570) ≤ (reprice:ℝ)) :
    StageCharges.total StageCharges.p2 StageCharges.p3 ≤ (stageLog:ℝ) ∧
    StageCharges.total 0 StageCharges.sharp3 ≤ (sharp:ℝ) ∧
    StageCharges.total StageCharges.variation2 0 ≤ (variation:ℝ) ∧
    StageCharges.total StageCharges.gram2 StageCharges.gram3 ≤ (gramLog:ℝ) :=
  ⟨total_le .stage A ht, total_le .sharpTag A ht, total_le .variationTag A ht, total_le .gram A ht⟩

end Sarkozy.RecordInduction.Selected.StagePrice
