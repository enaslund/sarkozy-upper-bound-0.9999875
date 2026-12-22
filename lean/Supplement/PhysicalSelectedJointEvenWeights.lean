module

public import Supplement.PhysicalSelectedJointFixedSeries
public import Sarkozy.MeanCredit2.Evaluation

/-! The physical outside E-add reserve and the positive class coefficient
for all even-fold words, including their simultaneous marked-pair mean. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.BlockSpecPaper Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.Allocation Sarkozy.ClassData
  Sarkozy.FirstStagePaper Sarkozy.PartVRecords Sarkozy.MiddleComparison Sarkozy.MeanCredit2 Sarkozy.PaperNumbers ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

theorem outsideShare_bounds : 0 ≤ rH ∧ rH ≤ 1 := by norm_num [rH,rhoHq]

/-- The bound for the E-add part holds separately on each actual invariant
matching site. The generic record can keep its entire mass. -/
theorem physical_outside_share (w : Target.Weil) (L : ℕ) (a : ScaleAtom L) :
    rH*(meanMatchingResources w L a).2 ≤ meanAddWeight w L a := by
  rcases a with (q|b)|t
  · exact (mul_zero _).le
  · cases hs : blockSite b with
    | inr i => simp only [meanMatchingResources,hs,meanAddWeight,mul_zero,le_rfl]
    | inl i =>
      let hn := blockNonempty w b
      let D := jointFrame b i hn
      let r := 1/Real.sqrt (blockLeast b:ℝ)
      let bl := (blockLeast b:ℝ)
      have hx := siteStart_le_blockLeast b
      rw [hs] at hx
      have hb : (36:ℝ)<bl := lt_of_lt_of_le (BlockAdapter.pieceStart_gt_36 i)
        (Nat.cast_le.mpr (show pieceStart i≤blockLeast b from hx))
      have hr : 0<r := one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith only [hb]))
      have hw : 0<D.W.w .D := by
        change 0<((Sarkozy.MiddleRecords.CompletionData.record i).wD:ℝ)
        exact_mod_cast (pieceResourceGates i).1
      have hv : 2*D.W.w .D≤D.W.v .D := by
        apply (le_div_iff₀ hw).mp
        have h := (Rat.cast_le (K:=ℝ)).mpr (pieceResourceGates i).2.1
        push_cast at h
        exact h
      have hρ : 0≤(rhoHq:ℝ) := by norm_num [rhoHq]
      have hm : D.hCoef ≤ (rhoHq:ℝ)*(D.W.v .D*r^2) := calc
        _ = (6/(r*(bl-3)))*(D.W.w .D*r^2) := by
          change 2*D.W.w .S*r*(3/(bl-3)) = _
          rw [show D.W.w .S=D.W.w .D by rfl]
          field_simp [hr.ne',show bl-3≠0 by linarith only [hb]]
          ring
        _ ≤ (2*(rhoHq:ℝ))*(D.W.w .D*r^2) :=
          mul_le_mul_of_nonneg_right (jointCorrectionScale hs) (mul_nonneg hw.le (sq_nonneg _))
        _ = (rhoHq:ℝ)*((2*D.W.w .D)*r^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv (sq_nonneg _)) hρ
      have hrH : rH=1/(1+(rhoHq:ℝ)) := by unfold rH;push_cast;rfl
      have hcoef : rH*(D.W.v .D*r^2+D.hCoef)≤D.W.v .D*r^2 := by
        rw [hrH,one_div,←div_eq_inv_mul]
        apply (div_le_iff₀ (by linarith only [hρ])).mpr
        linarith only [hm]
      have h := mul_le_mul_of_nonneg_left hcoef (inv_nonneg.mpr D.P_pos.le)
      simp only [meanAddWeight,meanMatchingResources,hs]
      change rH*(D.P⁻¹*(D.W.v .D*r^2+D.hCoef))≤D.P⁻¹*(D.W.v .D*r^2)
      linarith only [h]
  · exact (mul_zero _).le

theorem polarMatchingProduct_ge_share (w : Target.Weil) {L : ℕ} (s : ScaleAtom L → MeanSupport.Coarse) :
    rH^(matchingMask s).card*meanMatchingProduct w L s true ≤ polarMatchingProduct w s := by
  classical
  have h₀ (a : ScaleAtom L) : 0≤ (meanMatchingResources w L a).2 := (meanResources_order w L a).2.1.trans (meanResources_order w L a).2.2
  have h := prod_le_prod₀ (s:=matchingMask s) (fun a _ => mul_nonneg outsideShare_bounds.1 (h₀ a))
    (fun a _ => physical_outside_share w L a)
  rw [prod_mul_distrib,prod_const] at h
  simpa only [meanMatchingProduct,polarMatchingProduct,ite_true,add_zero,←prod_filter,matchingMask] using h

/-- The common positive-polynomial coefficient of the even fold family on
a degree with n true invariant and g true generic outside sites. -/
noncomputable def evenDegreeRate (k n g : ℕ) : ℝ :=
  63*(pureFoldCostQ k:ℝ)-((sigmaQ^k*rhoMeanQ (decide (g=0)) n:ℚ):ℝ)-
    (if k=2 then (4/(hStar:ℝ)^2)*rH^(n+g)/((k+n+g).choose 2:ℝ) else 0)

theorem evenDegreeRate_nonneg {k : ℕ} (hk : EvenFoldDegree k) (n g : ℕ) : 0 ≤ evenDegreeRate k n g := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (actual_even_word_gate hk n (decide (g=0))).2
  have hcoef : 0 ≤ 4/(hStar:ℝ)^2 := div_nonneg (by norm_num) (sq_nonneg _)
  have hpow : rH^(n+g)≤1 := pow_le_one₀ outsideShare_bounds.1 outsideShare_bounds.2
  unfold evenDegreeRate
  by_cases he : k=2
  · have hc : 1 ≤ ((k+n+g).choose 2:ℝ) := by
      exact_mod_cast (show 1 ≤ (k+n+g).choose 2 from Nat.choose_pos (by omega))
    have hu : 4/(hStar:ℝ)^2*rH^(n+g)/((k+n+g).choose 2:ℝ)≤4/(hStar:ℝ)^2 :=
      (div_le_self (mul_nonneg hcoef (pow_nonneg outsideShare_bounds.1 _)) hc).trans (mul_le_of_le_one_right hcoef hpow)
    simp only [he,ite_true] at h ⊢
    push_cast at h ⊢
    subst k
    linarith only [h,hu]
  · simp only [he,ite_false,sub_zero] at h ⊢
    push_cast at h ⊢
    linarith only [h]

end Sarkozy.RecordInduction.Selected.Repair
