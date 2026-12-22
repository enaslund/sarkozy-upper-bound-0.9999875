module

public import Supplement.PhysicalSelectedMiddleMatchingPairTarget

/-! Direct comparison of the physical two-matching remainder polynomial with
its published piece-start coefficients on all 33 pieces, including the case
of equal piece indices. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.TheoremC Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps
  Sarkozy.MainAnchor Sarkozy.FirstStagePaper Sarkozy.MainFinal Sarkozy.MiddleRecords MatchingPair

set_option maxRecDepth 8192
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024

noncomputable def pieceLead (i : Fin 33) (α : ℝ) := α/(1-1/(pieceStart i:ℝ))
noncomputable def pieceRem (b : Blk) (i : Fin 33) (α : ℝ) :=
  rEX (1/(pieceStart i:ℝ)) (1/(Nat.sqrt (pieceStart i):ℝ))*α*radius b^2

theorem site_rates (b : Blk) (i : Fin 33) (hs : blockSite b=.inl i) {α : ℝ} (ha : 0≤α) :
    (0≤leadPrice b α ∧ leadPrice b α≤pieceLead i α) ∧ (0≤remPrice b α ∧ remPrice b α≤pieceRem b i α) := by
  have hp : 100≤pieceStart i := (by decide : 100≤PartV.Q3).trans (pieceStart_ge_Q3 i)
  have hpr : (100:ℝ)≤pieceStart i := by exact_mod_cast hp
  have hb : pieceStart i ≤ blockLeast b := by
    obtain ⟨k,hk⟩:=blockLeast_mem b
    rw [←hk]
    exact (blockPrimes_mem_piece hs k).1
  have hbr : (pieceStart i:ℝ)≤blockLeast b := by exact_mod_cast hb
  have hq:=one_div_le_one_div_of_le (by linarith : (0:ℝ)<pieceStart i) hbr
  have hd : (0:ℝ)<1-1/(pieceStart i:ℝ) := by
    rw [sub_pos,div_lt_one (by linarith)]
    linarith
  have hD : 1-1/(pieceStart i:ℝ)≤1-1/(blockLeast b:ℝ) := by linarith only [hq]
  exact ⟨⟨div_nonneg ha (hd.le.trans hD),div_le_div_of_nonneg_left ha hd hD⟩,
    ⟨mul_nonneg (mul_nonneg (by norm_num) ha) (sq_nonneg _),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (piece_price_ge i) ha) (sq_nonneg _)⟩⟩

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
