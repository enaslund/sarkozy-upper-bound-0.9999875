module

public import Supplement.PhysicalSelectedJointScalarWords

/-! Exact quadratic polarization coefficient, including the multiplicity
of the marked pair and the true outside E-add masses. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.MainTarget
  Sarkozy.BlockSpecPaper Sarkozy.Allocation Sarkozy.ClassData Sarkozy.PaperNumbers ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

private theorem fold_subset_active {J : Type} [Fintype J] (f : J → Bool) (σ : J → MeanSupport.Coarse)
    (fit : MeanSupport.Fits f σ) : foldMask σ ⊆ activeMask f := by
  intro a ha
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  cases h : f a with
  | true => rfl
  | false => exact False.elim (MeanSupport.Coarse.noConfusion ((mem_filter.mp ha).2.symm.trans ((fit a).mpr h)))

noncomputable def polarMatchingProduct {L : ℕ} (w : Target.Weil) (σ : ScaleAtom L → MeanSupport.Coarse) :=
  ∏ a,if σ a=.matching then meanAddWeight w L a else 1

private theorem polar_word_on_fold {L : ℕ} (w : Target.Weil) (f : ScaleAtom L → Bool) (σ : ScaleAtom L → MeanSupport.Coarse)
    (fit : MeanSupport.Fits f σ) :
    (∏ a,polarSiteWeight w f (foldMask σ) a (σ a))=
       (2/(hStar:ℝ))^(foldMask σ).card*foldRawPrice w σ*polarMatchingProduct w σ := by
  classical
  have eq (a : ScaleAtom L) : polarSiteWeight w f (foldMask σ) a (σ a)=
      ((if a∈foldMask σ then 2/(hStar:ℝ) else 1)*
        (if σ a=.fold then (meanMatchingResources w L a).1 else 1))*
        (if σ a=.matching then meanAddWeight w L a else 1) := by
    simp only [polarSiteWeight,foldMask,mem_filter,mem_univ,true_and]
    cases h : σ a with
    | inactive =>
      have hf := (fit a).mp h
      simp only [hf,Bool.false_eq_true,ite_false,reduceCtorEq,ite_true,mul_one]
    | generic =>
      have hf : f a=true := by
        cases e : f a with
        | true => rfl
        | false => cases ((fit a).mpr e).symm.trans h
      simp only [hf,ite_true,reduceCtorEq,ite_false,mul_one]
    | matching =>
      have hf : f a=true := by
        cases e : f a with
        | true => rfl
        | false => cases ((fit a).mpr e).symm.trans h
      simp only [hf,ite_true,reduceCtorEq,ite_false,one_mul]
    | fold =>
      simp only [ite_true,reduceCtorEq,ite_false,mul_one]
      ring
  simp_rw [eq]
  rw [prod_mul_distrib,prod_mul_distrib,Fintype.prod_ite_mem,prod_const]
  rfl

/-- For a compatible coarse word only its own two fold sites can supply
the marked pair. Every matching site left outside contributes its actual
E-add weight. -/
theorem averagedPolarCoefficient_eq {L : ℕ} (w : Target.Weil) (f : ScaleAtom L → Bool) (σ : ScaleAtom L → MeanSupport.Coarse)
    (fit : MeanSupport.Fits f σ) :
    averagedPolarCoefficient w f σ=
      if (foldMask σ).card=2 then
        ((4/(hStar:ℝ)^2)*foldRawPrice w σ*polarMatchingProduct w σ)/((activeMask f).card.choose 2:ℝ)
      else 0 := by
  classical
  let E := activeMask f
  let F := foldMask σ
  let p (T : Finset (ScaleAtom L)) := ∏ a,polarSiteWeight w f T a (σ a)
  have zero (T) (h : T≠F) : p T=0 := polar_product_zero w f T σ h
  change (∑ T∈E.powersetCard 2,p T)/_=_
  by_cases hk : F.card=2
  · have hm : F∈E.powersetCard 2 := mem_powersetCard.mpr ⟨fold_subset_active f σ fit,hk⟩
    rw [ite_eq_left hk,sum_eq_single_of_mem F hm (fun T _ h => zero T h)]
    have hp := polar_word_on_fold w f σ fit
    change p F=(2/(hStar:ℝ))^F.card*foldRawPrice w σ*polarMatchingProduct w σ at hp
    rw [hp,hk]
    rw [card_powersetCard]
    ring
  · rw [ite_eq_right hk,sum_eq_zero]
    · exact zero_div _
    · intro T ht
      apply zero
      rintro rfl
      exact hk (mem_powersetCard.mp ht).2

/-- Common mean coefficient as the three class-shape terms plus the
single marked quadratic-fold coupon. -/
theorem commonMeanRate_eq_scalar {L : ℕ} (w : Target.Weil) (f : ScaleAtom L → Bool) (σ : ScaleAtom L → MeanSupport.Coarse)
    (fit : MeanSupport.Fits f σ) :
    commonMeanRate w f σ=
      (if (foldMask σ).card=2 then ((4/(hStar:ℝ)^2)*foldRawPrice w σ*polarMatchingProduct w σ)/((activeMask f).card.choose 2:ℝ) else 0)+
      rawMeanPrice w σ*selectedMeanShape (relativeMatching w σ) (foldMask σ).card (matchingMask σ).card (meanPureMask f σ) := by
  rw [commonMeanRate,averagedPolarCoefficient_eq w f σ fit,←commonRates_eq_shape w f σ fit]
  ring

end Sarkozy.RecordInduction.Selected.Repair
