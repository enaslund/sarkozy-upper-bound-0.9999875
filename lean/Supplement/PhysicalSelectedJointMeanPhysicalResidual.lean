module

public import Supplement.PhysicalSelectedJointMeanCommonCredit
public import Supplement.PhysicalSelectedJointMeanShapes

/-! Positivity of the signed comparison coefficient after subtracting the
four actual simultaneous mean coupons on an individual realized diagonal. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.Allocation Sarkozy.ClassData ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

noncomputable def meanPureMask {J : Type} [Fintype J] (f : J → Bool) (σ : J → MeanSupport.Coarse) :=
  decide (MeanSupport.coarseCount f σ .generic=0)

private theorem eta_cast {J : Type} [Fintype J] (f : J → Bool) (σ : J → MeanSupport.Coarse) (n : ℕ) :
    (etaMeanQ (meanPureMask f σ) n:ℝ)=if MeanSupport.coarseCount f σ .generic=0 ∧ n≤10 then (etaQ n:ℝ) else (eta0:ℝ) := by
  unfold etaMeanQ meanPureMask
  simp only [decide_eq_true_eq]
  split_ifs <;> rfl

private theorem zeta_cast {J : Type} [Fintype J] (f : J → Bool) (σ : J → MeanSupport.Coarse) (n : ℕ) :
    (zetaMeanQ (meanPureMask f σ) n:ℝ)=if MeanSupport.coarseCount f σ .generic=0 ∧ n≤9 then (zetaQ n:ℝ) else (zeta0:ℝ) := by
  unfold zetaMeanQ meanPureMask
  simp only [decide_eq_true_eq]
  split_ifs <;> rfl

private theorem rho_cast {J : Type} [Fintype J] (f : J → Bool) (σ : J → MeanSupport.Coarse) (n : ℕ) :
    (rhoMeanQ (meanPureMask f σ) n:ℝ)=if MeanSupport.coarseCount f σ .generic=0 ∧ n≤10 then (rhoQ:ℝ)^n else 1 := by
  unfold rhoMeanQ meanPureMask
  simp only [decide_eq_true_eq]
  split_ifs <;> push_cast <;> rfl

noncomputable def rawMeanPrice {L : ℕ} (w : Target.Weil) (σ : ScaleAtom L → MeanSupport.Coarse) :=
  foldRawPrice w σ*meanMatchingProduct w L σ true

theorem rawMeanPrice_nonneg {L : ℕ} (w : Target.Weil) (σ : ScaleAtom L → MeanSupport.Coarse) :
    0 ≤ rawMeanPrice w σ := by
  rw [rawMeanPrice,←rawMeanSite_prod]
  exact prod_nonneg (fun a _ => rawMeanSite_nonneg w σ a)

theorem commonRates_eq_shape {L : ℕ} (w : Target.Weil) (f : ScaleAtom L → Bool)
    (σ : ScaleAtom L → MeanSupport.Coarse) (fit : MeanSupport.Fits f σ) :
    paperFamilyRate w f σ .matching+paperFamilyRate w f σ .odd+paperFamilyRate w f σ .even =
      rawMeanPrice w σ*selectedMeanShape (relativeMatching w σ) (foldMask σ).card (matchingMask σ).card (meanPureMask f σ) := by
  classical
  let k := (foldMask σ).card
  let n := (matchingMask σ).card
  let z := relativeMatching w σ
  let p := meanPureMask f σ
  have hk : MeanSupport.coarseCount f σ .fold=k := coarseCount_fold f σ fit
  have hn : MeanSupport.coarseCount f σ .matching=n := coarseCount_matching f σ fit
  have em : meanFibreAdmissible f σ .matching ↔ k=0 ∧ 2≤n := by simp [meanFibreAdmissible,foldFamilyAdmissible,hk,hn]
  have eo : meanFibreAdmissible f σ .odd ↔ OddFoldDegree k ∧ 1≤n := by simp [meanFibreAdmissible,foldFamilyAdmissible,OddFoldDegree,hk,hn]
  have ee : meanFibreAdmissible f σ .even ↔ EvenFoldDegree k := by simp [meanFibreAdmissible,foldFamilyAdmissible,EvenFoldDegree,hk]
  have h₁ : paperFamilyRate w f σ .matching=rawMeanPrice w σ*(if k=0 ∧ 2≤n then (etaMeanQ p n:ℝ)*secondSum z else 0) := by
    rw [paperFamilyRate]
    by_cases h : k=0 ∧ 2≤n
    · rw [ite_eq_left (em.mpr h),ite_eq_left h,foldFactor_product,eta_cast,rawMeanPrice,paperMeanCoefficient]
      change _ * ((sigmaQ:ℝ)^k*_)=_
      rw [h.1,pow_zero,one_mul]
      ring
    · rw [ite_eq_right (fun he => h (em.mp he)),ite_eq_right h,mul_zero]
  have h₂ : paperFamilyRate w f σ .odd=rawMeanPrice w σ*(if OddFoldDegree k ∧ 1≤n then ((sigmaQ^k*zetaMeanQ p n:ℚ):ℝ)*firstSum z else 0) := by
    rw [paperFamilyRate]
    by_cases h : OddFoldDegree k ∧ 1≤n
    · rw [ite_eq_left (eo.mpr h),ite_eq_left h,foldFactor_product,rawMeanPrice,paperMeanCoefficient]
      push_cast
      rw [zeta_cast]
      ring
    · rw [ite_eq_right (fun he => h (eo.mp he)),ite_eq_right h,mul_zero]
  have h₃ : paperFamilyRate w f σ .even=rawMeanPrice w σ*(if EvenFoldDegree k then ((sigmaQ^k*rhoMeanQ p n:ℚ):ℝ) else 0) := by
    rw [paperFamilyRate]
    by_cases h : EvenFoldDegree k
    · rw [ite_eq_left (ee.mpr h),ite_eq_left h,foldFactor_product,rawMeanPrice,paperMeanCoefficient]
      push_cast
      rw [rho_cast]
      ring
    · rw [ite_eq_right (fun he => h (ee.mp he)),ite_eq_right h,mul_zero]
  rw [h₁,h₂,h₃,selectedMeanShape,mul_add,mul_add]

/-- The signed word's conservative comparison charge, with orientation-specific
aligned/split matching caps and the full allowed fold variance. -/
noncomputable def commonComparisonRate {L : ℕ} (w : Target.Weil) (σ : ScaleAtom L → MeanSupport.Coarse) (j : ScaleAtom L → Fin 2) :=
  rawMeanPrice w σ*selectedGrossShape (relativeMatching w σ) (fun a => j a.val) (foldMask σ).card (matchingMask σ).card

/-- The joint residual is nonnegative at each actual normalized energy,
before averaging record words or applying the induction upper bound. -/
theorem commonMeanRate_le_comparison {L : ℕ} (w : Target.Weil) (f : ScaleAtom L → Bool) (hm : CommonMiddleMask f)
    (σ : ScaleAtom L → MeanSupport.Coarse) (fit : MeanSupport.Fits f σ) (j : ScaleAtom L → Fin 2) :
    commonMeanRate w f σ ≤ 63*commonComparisonRate w σ j := by
  let A := rawMeanPrice w σ
  have hp := averagedPolarCoefficient_le w f σ hm.2
  have he := commonRates_eq_shape w f σ fit
  have hg := mul_le_mul_of_nonneg_left (selected_shape_residual (relativeMatching w σ) (relativeMatching_nonneg w σ)
    (fun a => j a.val) (foldMask σ).card (matchingMask σ).card (meanPureMask f σ)) (rawMeanPrice_nonneg w σ)
  rw [mul_add] at hg
  change averagedPolarCoefficient w f σ ≤ _*A at hp
  change _=A*_ at he
  change A*_+A*_≤A*(63*_) at hg
  unfold commonMeanRate commonComparisonRate
  change _ ≤ 63*(A*_)
  linarith only [he,hp,hg]

end Sarkozy.RecordInduction.Selected.Repair
