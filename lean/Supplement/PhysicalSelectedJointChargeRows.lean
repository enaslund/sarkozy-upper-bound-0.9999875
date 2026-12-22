module

public import Supplement.PhysicalSelectedJointSitePrice
public import Supplement.PhysicalSelectedJointDegreeSeries
public import Supplement.SelectedStageRepricing

/-! Normalized second- and third-degree block charges for the physical
middle residual. The invariant charge retains the full matching correction. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.PublishedMiddlePrice

open Finset Sarkozy.PartV Sarkozy.PaperNumbers Sarkozy.PartVLaws Sarkozy.MiddleRecords
  Sarkozy.CancellationSteps Sarkozy.BlockSpecPaper Sarkozy.MainTarget Sarkozy.FirstStagePaper
  Sarkozy.RecordExpansion Sarkozy.BlockAdapter Sarkozy.PartVRecords ChosenMiddle
open CompletionData

def arm2 (i : Fin 33) : ℚ := 2*(record i).wD
def inv2 (i : Fin 33) : ℚ := 2*(record i).vD
def inv3 (i : Fin 33) : ℚ := 12*(record i).wD/(1-3/(pieceStart i:ℚ))
def gen3 (i : Fin 33) : ℚ := 2*(record i).vD*((record i).f₁+(record i).h₁)

local notation "sel" => paperSelAt (paperAtomMap (paperBlockOf paperCell)) decay
local notation "scale" => BlockSpecPaper.blockScale

private theorem site_charges (w : Target.Weil) (b : Blk) :
    let weight := StageCharges.normalizer b * sel (.inr b)
    physicalArmCharge w b ≤ siteLin (fun i => (arm2 i : ℝ)) 0 b weight (blockSite b) ∧
    physicalInvariantCharge w b ≤ siteLin (fun i => (inv2 i : ℝ)) (fun i => (inv3 i : ℝ)) b weight (blockSite b) ∧
    physicalGenericCharge w b ≤ siteLin 0 (fun i => (gen3 i : ℝ)) b weight (blockSite b) := by
  dsimp only
  unfold physicalArmCharge physicalInvariantCharge physicalGenericCharge
  rw [squareSitePrice_block]
  change 2*(meanMatchingResources w 0 (.inl (.inr b))).1*_ ≤ _ ∧
    2*(meanMatchingResources w 0 (.inl (.inr b))).2*_ ≤ _ ∧
    meanGenericMass w 0 (.inl (.inr b))*_ ≤ _
  cases hs : blockSite b with
  | inr t =>
    simp [meanMatchingResources,meanGenericMass,hs,siteLin]
  | inl i =>
    let W := pieceWeights i
    let I := pieceInputs i
    let r := scale b
    let N := (midPoly W r)⁻¹
    let s := sel (.inr b)
    have hn : StageCharges.normalizer b = N := by simp only [StageCharges.normalizer,hs,N,r,W]
    have ha : (arm2 i : ℝ) = 2*W.w .D := by simp only [arm2,Rat.cast_mul,Rat.cast_ofNat]; rfl
    have hv : (inv2 i : ℝ) = 2*W.v .D := by simp only [inv2,Rat.cast_mul,Rat.cast_ofNat]; rfl
    have hh : (inv3 i : ℝ) = 12*W.w .S/(1-3/(pieceStart i : ℝ)) := by
      simp only [inv3,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat,Rat.cast_natCast]; rfl
    have hg : (gen3 i : ℝ) = 2*W.v .D*(I.f₁+I.h₁) := by
      simp only [gen3,Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat]; rfl
    simp only [meanMatchingResources,meanGenericMass,hs,siteLin,ha,hv,hh,hg,hn,Pi.zero_apply,zero_mul,add_zero,zero_add]
    let t := 1/√(blockLeast b:ℝ)
    have ht : t = r := by
      unfold t r BlockSpecPaper.blockScale
      rw [Real.rpow_neg (Nat.cast_nonneg _), ←Real.sqrt_eq_rpow, one_div]
    change 2*((midPoly W t)⁻¹*(W.w .D*t^2))*s ≤ _ ∧
      2*((midPoly W t)⁻¹*(W.v .D*t^2 + 2*W.w .S*t*(3/((blockLeast b:ℝ)-3))))*s ≤ _ ∧
      2*((midPoly W t)⁻¹*((I.f₁+I.h₁)*t)*(W.v .D*t^2))*s ≤ _
    rw [ht]
    refine ⟨(le_of_eq (by dsimp only [N,r,s]; ring)), ?_, (le_of_eq (by dsimp only [N,r,s]; ring))⟩
    let G := middleFrame (primes b) (blockNonempty w b) ((root i).law (primes b) (blockNonempty w b))
      W I (blockScale_pos b).le (blockLeast b) (classThree_blockPrimes b)
    have hb := siteStart_le_blockLeast b
    rw [hs] at hb
    have hscale := G.r_div_le (blockScale_sq_mul b)
      (show (3:ℝ) < pieceStart i by linarith only [pieceStart_gt_36 i])
      (Nat.cast_le.mpr (show pieceStart i ≤ blockLeast b from hb))
    change r/((blockLeast b:ℝ)-3) ≤ r^3/(1-3/(pieceStart i:ℝ)) at hscale
    have hN : 0 ≤ N := inv_nonneg.mpr (zero_le_one.trans (one_le_midPoly W (blockScale_pos b).le))
    have hs0 : 0 ≤ s := by
      change 0 ≤ sel (.inr b)
      rw [StagePrice.sel_exp]
      exact (Real.exp_pos _).le
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscale (mul_nonneg (by norm_num : 0 ≤ (12:ℝ)) (W.w_nonneg .S))) hN) hs0
    change 2*(N*(W.v .D*r^2 + 2*W.w .S*r*(3/((blockLeast b:ℝ)-3))))*s ≤
      (2*W.v .D*r^2 + 12*W.w .S/(1-3/(pieceStart i:ℝ))*r^3)*(N*s)
    calc _ = 2*W.v .D*r^2*(N*s) + N*(12*W.w .S*(r/((blockLeast b:ℝ)-3)))*s := by ring
         _ ≤ 2*W.v .D*r^2*(N*s) + N*(12*W.w .S*(r^3/(1-3/(pieceStart i:ℝ))))*s :=
           add_le_add le_rfl hm
         _ = _ := by ring

/-- All three physical totals are bounded by the same normalized stage charges
used in the histogram. Blocks outside the middle pieces have zero charge. -/
theorem charge_totals_le (w : Target.Weil) :
    (physicalMiddleTotals w).1 ≤ StageCharges.total (fun i => (arm2 i : ℝ)) 0 ∧
    (physicalMiddleTotals w).2.1 ≤ StageCharges.total (fun i => (inv2 i : ℝ)) (fun i => (inv3 i : ℝ)) ∧
    (physicalMiddleTotals w).2.2 ≤ StageCharges.total 0 (fun i => (gen3 i : ℝ)) := by
  dsimp only [physicalMiddleTotals,StageCharges.total,StageCharges.charge]
  rw [← sum_siteLin, ← sum_siteLin, ← sum_siteLin]
  exact ⟨sum_le_sum fun b _ => (site_charges w b).1, sum_le_sum fun b _ => (site_charges w b).2.1,
    sum_le_sum fun b _ => (site_charges w b).2.2⟩

end Sarkozy.RecordInduction.Selected.Repair.PublishedMiddlePrice
