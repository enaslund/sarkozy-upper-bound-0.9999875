module

public import Supplement.PhysicalSelectedJointEvenCompletion
public import Supplement.PhysicalSelectedJointMarkedCompletion

/-! The two remaining nonzero middle families use two marked matching
positions, or one marked position after an odd number of folds. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.BlockSpecPaper Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.Allocation Sarkozy.ClassData
  Sarkozy.FirstStagePaper Sarkozy.PartVRecords Sarkozy.MiddleComparison Sarkozy.MeanCredit2 Sarkozy.PaperNumbers ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

noncomputable def pairDegreeRate (n g : ℕ) : ℝ :=
  63*(((wQ 12:ℝ)+(wQ 13:ℝ))/2)-(etaMeanQ (decide (g=0)) n:ℝ)

noncomputable def oddDegreeRate (k n g : ℕ) : ℝ :=
  63/4-((sigmaQ^k*zetaMeanQ (decide (g=0)) n:ℚ):ℝ)

theorem pairDegreeRate_nonneg {n : ℕ} (h : 2≤n) (g : ℕ) : 0≤ pairDegreeRate n g := by
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr (actual_matching_word_gate h (decide (g=0)) true).2
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr (actual_matching_word_gate h (decide (g=0)) false).2
  simp only [matchingWordCostQ,ite_true,Bool.false_eq_true,ite_false,Rat.cast_mul,Rat.cast_ofNat] at h₁ h₂
  unfold pairDegreeRate
  linarith only [h₁,h₂]

theorem oddDegreeRate_nonneg {k n : ℕ} (hk : OddFoldDegree k) (hn : 1≤n) (g : ℕ) : 0≤ oddDegreeRate k n g := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (actual_odd_word_gate hk hn (decide (g=0))).2
  simpa only [oddDegreeRate,sub_nonneg,Rat.cast_div,Rat.cast_ofNat] using h

theorem physical_arm_as_mark (w : Target.Weil) (b : Blk) :
    physicalArmCharge w b=physicalInvariantCharge w b*fixedMatchingRatio w b := by
  unfold physicalArmCharge physicalInvariantCharge fixedMatchingRatio
  let a : ScaleAtom 0 := .inl (.inr b)
  change 2*(meanMatchingResources w 0 a).1*squareSitePrice 0 a=2*(meanMatchingResources w 0 a).2*squareSitePrice 0 a*((meanMatchingResources w 0 a).1/(meanMatchingResources w 0 a).2)
  cases hs : blockSite b with
  | inr i =>
    have e : meanMatchingResources w 0 a=(0,0) := by simp only [a,meanMatchingResources,hs]
    rw [e];ring
  | inl i =>
    let hn := blockNonempty w b
    let D := matchingResources b i hn
    have hβ : D.2≠0 := (jointMatchingRatio hs hn ((root i).law _ hn)).2.1.ne'
    have e : meanMatchingResources w 0 a=D := by simp only [a,meanMatchingResources,hs,D]
    rw [e]
    change 2*D.1*_=(2*D.2*_)*(D.1/D.2)
    field_simp

private theorem ordered_square {J : Type} [DecidableEq J] (S : Finset J) (z : J → ℝ) :
    ((∑ a∈S,z a)^2-(∑ a∈S,(z a)^2))/2=(∑ a∈S,∑ b∈S.erase a,z a*z b)/2 := by
  have h (a) (ha : a∈S) : (∑ b∈S.erase a,z a*z b)=z a*(∑ b∈S,z b)-(z a)^2 := by
    have e := sum_erase_add (s:=S) (f:=fun b => z a*z b) ha
    rw [show (∑ b∈S,z a*z b)=z a*(∑ b∈S,z b) from (mul_sum ..).symm] at e
    linarith only [e]
  rw [sum_congr rfl h,sum_sub_distrib,←sum_mul,pow_two]

private theorem fixed_ratios (w : Target.Weil) (s : Blk → MeanSupport.Coarse) :
    firstSum (relativeMatching w (extendMiddle 0 s))=(∑ b∈matchingMask s,fixedMatchingRatio w b) ∧
    secondSum (relativeMatching w (extendMiddle 0 s))=(∑ a∈matchingMask s,∑ b∈(matchingMask s).erase a,fixedMatchingRatio w a*fixedMatchingRatio w b)/2 := by
  have h (p : ℝ → ℝ) : (∑ a : matchingMask (extendMiddle 0 s),p (relativeMatching w (extendMiddle 0 s) a))=
      ∑ b∈matchingMask s,p (fixedMatchingRatio w b) := by
    let r (a : ScaleAtom 0) := (meanMatchingResources w 0 a).1/(meanMatchingResources w 0 a).2
    change (∑ a : matchingMask (extendMiddle 0 s),p (r a.val))=_
    rw [sum_coe_sort (matchingMask (extendMiddle 0 s)) (fun a => p (r a)),
      show matchingMask (extendMiddle 0 s)=(matchingMask s).map (blockInjection 0) from colourSites_extend 0 s (fun c => c=.matching) (by decide),sum_map]
    rfl
  have h₁ : firstSum (relativeMatching w (extendMiddle 0 s))=∑ b∈matchingMask s,fixedMatchingRatio w b := h id
  refine ⟨h₁,?_⟩
  rw [secondSum,h₁,h (fun t => t^2),ordered_square]

private theorem masks_pure {J : Type} [Fintype J] (s : J → MeanSupport.Coarse) :
    meanPureMask (coarseFlag s) s=decide ((genericMask s).card=0) := by
  unfold meanPureMask
  have e : MeanSupport.coarseCount (coarseFlag s) s .generic=(genericMask s).card := by
    apply congrArg card
    ext a
    cases h : s a <;> simp [genericMask,coarseFlag,h]
  rw [e]

noncomputable def markedScalarShape {J : Type} [Fintype J] (z : J → ℝ) (k n g : ℕ) := open Classical in
  (if k=0 ∧ 2≤n then pairDegreeRate n g*secondSum z else 0)+
    (if OddFoldDegree k ∧ 1≤n then oddDegreeRate k n g*firstSum z else 0)

private theorem gross_sub_mean_marked {J : Type} [Fintype J] (z : J → ℝ) (k n g : ℕ) (he : ¬EvenFoldDegree k) :
    63*scalarGrossShape z k n-selectedMeanShape z k n (decide (g=0))=markedScalarShape z k n g := by
  classical
  unfold scalarGrossShape selectedMeanShape markedScalarShape pairDegreeRate oddDegreeRate
  simp only [ite_eq_right he,add_zero]
  split_ifs <;> ring

private theorem non_even_price (w : Target.Weil) {L : ℕ} (s : ScaleAtom L → MeanSupport.Coarse) (he : ¬EvenFoldDegree (foldMask s).card) :
    scalarCoarsePrice w (coarseFlag s) s=coarseRawMonomial w s*
      markedScalarShape (relativeMatching w s) (patternDegrees s).1 (patternDegrees s).2.1 (patternDegrees s).2.2 := by
  have h₂ : (foldMask s).card≠2 := fun h => he (Or.inl h)
  rw [scalarCoarsePrice,scalarResidualCoefficient,commonMeanRate_eq_scalar w _ s ((fitting_iff_flag ..).mpr rfl),
    ite_eq_right h₂,zero_add,masks_pure,coarseRawMonomial]
  dsimp only [patternDegrees]
  rw [←gross_sub_mean_marked _ _ _ _ he]
  ring

attribute [local irreducible] foldMask matchingMask genericMask scalarCoarsePrice coarseRawMonomial

/-- For any fixed physical word the matching and odd charges use exactly
two unordered marks or one mark respectively, with its own physical arm
weight at each marked position. -/
theorem fixed_non_even_price (w : Target.Weil) (s : Blk → MeanSupport.Coarse) (he : ¬EvenFoldDegree (foldMask s).card) :
    let d := patternDegrees s
    let m := markedMonomial (physicalArmCharge w) (physicalInvariantCharge w) (physicalGenericCharge w)
    scalarCoarsePrice w (coarseFlag (extendMiddle 0 s)) (extendMiddle 0 s)=
      (if d.1=0 ∧ 2≤d.2.1 then pairDegreeRate d.2.1 d.2.2/2*m 2 s else 0)+
      (open Classical in if OddFoldDegree d.1 ∧ 1≤d.2.1 then oddDegreeRate d.1 d.2.1 d.2.2*m 1 s else 0) := by
  classical
  intro d m
  let X := physicalArmCharge w
  let V := physicalInvariantCharge w
  let G := physicalGenericCharge w
  let r := fixedMatchingRatio w
  have hdeg := patternDegrees_extend 0 s
  have hfold : (foldMask (extendMiddle 0 s)).card=(foldMask s).card := congrArg (fun u : BlockDegrees => u.1) hdeg
  have hh : ¬EvenFoldDegree (foldMask (extendMiddle 0 s)).card := by rw [hfold];exact he
  rw [non_even_price w _ hh,hdeg,fixed_monomial,markedScalarShape,(fixed_ratios w s).1,(fixed_ratios w s).2]
  change patternMonomial X V G s*((if d.1=0 ∧ 2≤d.2.1 then _ else 0)+(if OddFoldDegree d.1 ∧ 1≤d.2.1 then _ else 0))=_
  dsimp only [m]
  rw [marked_one_eq X V G r (physical_arm_as_mark w),marked_two_eq X V G r (physical_arm_as_mark w)]
  split_ifs <;> ring

end Sarkozy.RecordInduction.Selected.Repair
