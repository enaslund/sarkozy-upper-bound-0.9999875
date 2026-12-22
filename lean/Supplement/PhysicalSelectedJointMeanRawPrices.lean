module

public import Supplement.PhysicalSelectedJointMeanCommonDiagonals

/-! The actual marked polarization coefficient fits the same raw fold and
invariant matching price as the even family on its common labelled diagonal. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Sarkozy.TheoremC Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Labellings
  Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.MainTarget
  Sarkozy.PaperNumbers Sarkozy.ClassData Sarkozy.Allocation ChosenMiddle

set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

theorem meanResources_order (w : Target.Weil) (L : ℕ) (a : ScaleAtom L) :
    0 ≤ (meanMatchingResources w L a).1 ∧ 0 ≤ meanAddWeight w L a ∧
      meanAddWeight w L a ≤ (meanMatchingResources w L a).2 := by
  rcases a with (q|b)|j
  · exact ⟨le_rfl,le_rfl,le_rfl⟩
  · cases hs : blockSite b with
    | inr i => simp only [meanMatchingResources,meanAddWeight,hs,le_rfl,and_self]
    | inl i =>
      let hn := blockNonempty w b
      let D := jointFrame b i hn
      have hb : 3<D.b := by
        change 3<(blockLeast b:ℝ)
        exact_mod_cast (show 3<blockLeast b by have := two_pow_24_le_blockLeast b;omega)
      have hα := (jointMatchingRatio hs hn ((root i).law _ hn)).1.le
      have he : 0 ≤ D.P⁻¹*(D.W.v .D*D.r^2) := mul_nonneg (inv_nonneg.mpr D.P_pos.le) (mul_nonneg (D.W.v_nonneg _) (sq_nonneg _))
      have hE : D.P⁻¹*(D.W.v .D*D.r^2) ≤ D.P⁻¹*(D.W.v .D*D.r^2+D.hCoef) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (D.hCoef_nonneg hb)) (inv_nonneg.mpr D.P_pos.le)
      simp only [meanMatchingResources,meanAddWeight,hs]
      exact ⟨hα,he,hE⟩
  · exact ⟨le_rfl,le_rfl,le_rfl⟩

def foldMask {J : Type} [Fintype J] (σ : J → MeanSupport.Coarse) := univ.filter fun a => σ a=.fold

theorem coarseCount_fold {J : Type} [Fintype J] (f : J → Bool) (σ : J → MeanSupport.Coarse) (fit : MeanSupport.Fits f σ) :
    MeanSupport.coarseCount f σ .fold=(foldMask σ).card := by
  unfold MeanSupport.coarseCount foldMask
  apply congrArg card
  ext a
  simp only [mem_filter,mem_univ,true_and,Bool.and_eq_true_iff,beq_iff_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  cases e : f a with
  | true => rfl
  | false => exact False.elim (MeanSupport.Coarse.noConfusion (h.symm.trans ((fit a).mpr e)))

noncomputable def foldRawPrice (w : Target.Weil) {L : ℕ} (σ : ScaleAtom L → MeanSupport.Coarse) :=
  ∏ a,if σ a=.fold then (meanMatchingResources w L a).1 else 1

noncomputable def rawMeanSite (w : Target.Weil) {L : ℕ} (σ : ScaleAtom L → MeanSupport.Coarse) (a : ScaleAtom L) :=
  (if σ a=.fold then (meanMatchingResources w L a).1 else 1)*
    (if σ a=.matching then (meanMatchingResources w L a).2 else 1)

theorem rawMeanSite_nonneg (w : Target.Weil) {L : ℕ} (σ : ScaleAtom L → MeanSupport.Coarse) (a : ScaleAtom L) :
    0 ≤ rawMeanSite w σ a := by
  have h := meanResources_order w L a
  unfold rawMeanSite
  apply mul_nonneg <;> split_ifs <;> first | exact zero_le_one | exact h.1 | exact h.2.1.trans h.2.2

theorem rawMeanSite_prod (w : Target.Weil) {L : ℕ} (σ : ScaleAtom L → MeanSupport.Coarse) :
    (∏ a,rawMeanSite w σ a)=foldRawPrice w σ*meanMatchingProduct w L σ true := by
  simp only [rawMeanSite,prod_mul_distrib,foldRawPrice,meanMatchingProduct,ite_true,add_zero]

theorem foldFactor_product (w : Target.Weil) {L : ℕ} (σ : ScaleAtom L → MeanSupport.Coarse) :
    (∏ a,meanFoldFactor w σ a)=(sigmaQ:ℝ)^(foldMask σ).card*foldRawPrice w σ := by
  have e (a) : meanFoldFactor w σ a=(if σ a=.fold then (sigmaQ:ℝ) else 1)*
      (if σ a=.fold then (meanMatchingResources w L a).1 else 1) := by
    unfold meanFoldFactor
    split_ifs <;> simp
  simp_rw [e]
  rw [prod_mul_distrib,←prod_filter,prod_const]
  rfl

theorem relativeMatching_nonneg (w : Target.Weil) {L : ℕ} (σ : ScaleAtom L → MeanSupport.Coarse) (a : matchingMask σ) :
    0 ≤ relativeMatching w σ a := by
  have h := meanResources_order w L a
  exact div_nonneg h.1 (h.2.1.trans h.2.2)

theorem polar_product_zero {L : ℕ} (w : Target.Weil) (f : ScaleAtom L → Bool) (T : Finset (ScaleAtom L))
    (σ : ScaleAtom L → MeanSupport.Coarse) (hm : T≠foldMask σ) : (∏ a,polarSiteWeight w f T a (σ a))=0 := by
  classical
  obtain ⟨a,h⟩ := Finset.ext_iff.not.mp hm |> not_forall.mp
  apply prod_eq_zero (mem_univ a)
  by_cases ha : a∈T
  · have he : σ a≠.fold := fun e => h (iff_of_true ha (mem_filter.mpr ⟨mem_univ a,e⟩))
    simp only [polarSiteWeight,ha,ite_true,he,ite_false]
  · have he : σ a=.fold := (mem_filter.mp (by_contra fun hh => h (iff_of_false ha hh))).2
    simp only [polarSiteWeight,ha,ite_false,he,reduceCtorEq]
    cases f a <;> rfl

private theorem polar_site_upper {L : ℕ} (w : Target.Weil) (f : ScaleAtom L → Bool) (T : Finset (ScaleAtom L))
    (σ : ScaleAtom L → MeanSupport.Coarse) (hT : T=foldMask σ) (a : ScaleAtom L) :
    polarSiteWeight w f T a (σ a) ≤ (if a∈T then (2/(hStar:ℝ)) else 1)*rawMeanSite w σ a := by
  classical
  have hs := meanResources_order w L a
  by_cases ha : a∈T
  · have hm : a∈foldMask σ := hT ▸ ha
    have he : σ a=.fold := (mem_filter.mp hm).2
    simp only [polarSiteWeight,ha,ite_true,he,rawMeanSite,reduceCtorEq,ite_false,mul_one]
    exact le_of_eq (by ring)
  · simp only [polarSiteWeight,ha,ite_false,one_mul]
    cases hf : f a <;> cases hc : σ a <;> simp only [rawMeanSite,hc,ite_true,reduceCtorEq,ite_false,
      Bool.false_eq_true,mul_one,one_mul]
    all_goals first | exact le_rfl | exact zero_le_one | exact hs.2.1.trans hs.2.2 | exact hs.2.2 | exact hs.1

private theorem polar_site_nonneg {L : ℕ} (w : Target.Weil) (f : ScaleAtom L → Bool) (T : Finset (ScaleAtom L))
    (σ : ScaleAtom L → MeanSupport.Coarse) (a : ScaleAtom L) : 0 ≤ polarSiteWeight w f T a (σ a) := by
  have h := meanResources_order w L a
  have htwo : 0 ≤ 2*(meanMatchingResources w L a).1/(hStar:ℝ) := div_nonneg (mul_nonneg (by norm_num) h.1) (by norm_num [hStar])
  unfold polarSiteWeight
  split_ifs <;> first | exact le_rfl | exact zero_le_one | exact htwo | (cases σ a <;> first | exact le_rfl | exact zero_le_one | exact h.2.1)

theorem polarSiteWeight_nonneg {L : ℕ} (w : Target.Weil) (f : ScaleAtom L → Bool) (T : Finset (ScaleAtom L))
    (σ : ScaleAtom L → MeanSupport.Coarse) (a : ScaleAtom L) : 0 ≤ polarSiteWeight w f T a (σ a) :=
  polar_site_nonneg w f T σ a

noncomputable def averagedPolarCoefficient {L : ℕ} (w : Target.Weil) (f : ScaleAtom L → Bool) (σ : ScaleAtom L → MeanSupport.Coarse) :=
  let P := (activeMask f).powersetCard 2
  (∑ T∈P,∏ a,polarSiteWeight w f T a (σ a))/(P.card:ℝ)

/-- Disjoint marking places α only on quadratic fold classes. Its entire
contribution there is at most 4/H*² times the raw arm and β-background
monomial, before adding the even-fold mean credit. -/
theorem averagedPolarCoefficient_le {L : ℕ} (w : Target.Weil) (f : ScaleAtom L → Bool) (σ : ScaleAtom L → MeanSupport.Coarse)
    (hn : ((activeMask f).powersetCard 2).Nonempty) :
    averagedPolarCoefficient w f σ ≤ (if (foldMask σ).card=2 then (4/(hStar:ℝ)^2) else 0)*
      (foldRawPrice w σ*meanMatchingProduct w L σ true) := by
  classical
  let P := (activeMask f).powersetCard 2
  let Z := (if (foldMask σ).card=2 then (4/(hStar:ℝ)^2) else 0)*(foldRawPrice w σ*meanMatchingProduct w L σ true)
  have hraw : 0 ≤ foldRawPrice w σ*meanMatchingProduct w L σ true := (rawMeanSite_prod w σ) ▸ prod_nonneg (fun a _ => rawMeanSite_nonneg w σ a)
  have hR : 0 ≤ (4/(hStar:ℝ)^2) := div_nonneg (by norm_num) (sq_nonneg _)
  have hZ : 0 ≤ Z := mul_nonneg (ite_nonneg hR le_rfl) hraw
  have h (T : Finset (ScaleAtom L)) (hT : T∈P) : (∏ a,polarSiteWeight w f T a (σ a)) ≤ Z := by
    by_cases hm : T=foldMask σ
    · have hc : T.card=2 := (mem_powersetCard.mp hT).2
      have hf : (foldMask σ).card=2 := hm ▸ hc
      have hh := Finset.prod_le_prod₀ (s:=univ) (fun a _ => polar_site_nonneg w f T σ a) (fun a _ => polar_site_upper w f T σ hm a)
      rw [prod_mul_distrib,Fintype.prod_ite_mem,prod_const,hc,rawMeanSite_prod] at hh
      change _ ≤ (if _ then _ else _)*_ 
      rw [ite_eq_left hf]
      convert hh using 1
      ring
    · rw [polar_product_zero w f T σ hm]
      exact hZ
  apply (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hn))).mpr
  have hh := sum_le_sum h
  rwa [sum_const,nsmul_eq_mul,mul_comm] at hh

end Sarkozy.RecordInduction.Selected.Repair
