module

public import Supplement.PhysicalSelectedJointRepeatedBlocks

/-! The full native degree-two, degree-four and degree-six fold part,
with arbitrary invariant and generic outside blocks, is bounded by a
positive series in three physical totals. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.BlockSpecPaper Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.Allocation Sarkozy.ClassData
  Sarkozy.FirstStagePaper Sarkozy.PartVRecords Sarkozy.MiddleComparison Sarkozy.MeanCredit2 Sarkozy.PaperNumbers ChosenMiddle
  Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.Functional

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail

noncomputable def squareSitePrice (L : ℕ) (a : ScaleAtom L) := ((leastSquare (mods L a):ℕ):ℝ)^decay

private theorem site_product {J : Type} [Fintype J] [DecidableEq J] (s : J → MeanSupport.Coarse) (x : J → ℝ) :
    ∏ a∈coarseSites s,x a=(∏ a∈foldMask s,x a)*(∏ a∈matchingMask s,x a)*(∏ a∈genericMask s,x a) := by
  have eq : coarseSites s=(foldMask s ∪ matchingMask s) ∪ genericMask s := by
    ext a
    cases h : s a <;> simp [coarseSites,foldMask,matchingMask,genericMask,h]
  have hd : Disjoint (foldMask s) (matchingMask s) := by
    apply disjoint_left.mpr
    intro a hf hm
    cases (mem_filter.mp hf).2.symm.trans (mem_filter.mp hm).2
  have hg : Disjoint (foldMask s ∪ matchingMask s) (genericMask s) := by
    apply disjoint_left.mpr
    intro a ha hg
    rcases mem_union.mp ha with h|h <;> cases (mem_filter.mp h).2.symm.trans (mem_filter.mp hg).2
  rw [eq,prod_union hg,prod_union hd]

private theorem monomial_identity (w : Target.Weil) (L : ℕ) (s : ScaleAtom L → MeanSupport.Coarse) :
    coarseRawMonomial w s=patternMonomial
      (fun a => 2*(meanMatchingResources w L a).1*squareSitePrice L a)
      (fun a => 2*(meanMatchingResources w L a).2*squareSitePrice L a)
      (fun a => meanGenericMass w L a*squareSitePrice L a) s := by
  classical
  let q := squareSitePrice L
  have heF : (∏ a∈foldMask s,scalarSiteFactor w s a)=∏ a∈foldMask s,q a := by
    apply prod_congr rfl
    intro a ha
    simp only [scalarSiteFactor,meanOrientationMass,(mem_filter.mp ha).2,reduceCtorEq,ite_false,one_mul]
    rfl
  have heE : (∏ a∈matchingMask s,scalarSiteFactor w s a)=∏ a∈matchingMask s,q a := by
    apply prod_congr rfl
    intro a ha
    simp only [scalarSiteFactor,meanOrientationMass,(mem_filter.mp ha).2,reduceCtorEq,ite_false,one_mul]
    rfl
  have heG : (∏ a∈genericMask s,scalarSiteFactor w s a)=∏ a∈genericMask s,meanGenericMass w L a*q a := by
    apply prod_congr rfl
    intro a ha
    simp only [scalarSiteFactor,meanOrientationMass,(mem_filter.mp ha).2,ite_true]
    rfl
  rw [coarseRawMonomial,mask_of_flag,site_product,heF,heE,heG,patternMonomial,rawMeanPrice,foldRawPrice,meanMatchingProduct]
  simp only [ite_true,add_zero,←prod_filter,prod_mul_distrib,prod_const,pow_add,foldMask,matchingMask]
  dsimp only [q]
  ring

noncomputable def physicalArmCharge (w : Target.Weil) (b : Blk) := 2*(meanMatchingResources w 0 (blockInjection 0 b)).1*squareSitePrice 0 (blockInjection 0 b)
noncomputable def physicalInvariantCharge (w : Target.Weil) (b : Blk) := 2*(meanMatchingResources w 0 (blockInjection 0 b)).2*squareSitePrice 0 (blockInjection 0 b)
noncomputable def physicalGenericCharge (w : Target.Weil) (b : Blk) := meanGenericMass w 0 (blockInjection 0 b)*squareSitePrice 0 (blockInjection 0 b)

theorem fixed_monomial (w : Target.Weil) (s : Blk → MeanSupport.Coarse) :
    coarseRawMonomial w (extendMiddle 0 s)=patternMonomial (physicalArmCharge w) (physicalInvariantCharge w) (physicalGenericCharge w) s := by
  rw [monomial_identity]
  have hf : foldMask (extendMiddle 0 s)=(foldMask s).map (blockInjection 0) := colourSites_extend 0 s (fun c => c=.fold) (by decide)
  have hm : matchingMask (extendMiddle 0 s)=(matchingMask s).map (blockInjection 0) := colourSites_extend 0 s (fun c => c=.matching) (by decide)
  have hg : genericMask (extendMiddle 0 s)=(genericMask s).map (blockInjection 0) := colourSites_extend 0 s (fun c => c=.generic) (by decide)
  simp only [patternMonomial,hf,hm,hg,prod_map]
  rfl

theorem charge_positive (w : Target.Weil) (b : Blk) :
    0 ≤ physicalArmCharge w b ∧ 0 ≤ physicalInvariantCharge w b ∧ 0 ≤ physicalGenericCharge w b := by
  let a := blockInjection 0 b
  have q : 0 ≤ squareSitePrice 0 a := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h := meanResources_order w 0 a
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) h.1) q,mul_nonneg (mul_nonneg (by norm_num) (h.2.1.trans h.2.2)) q,?_⟩
  apply mul_nonneg _ q
  change 0 ≤ meanGenericMass w 0 (.inl (.inr b))
  cases hs : blockSite b with
  | inr i => simp only [meanGenericMass,hs,le_rfl]
  | inl i =>
    have facts := physical_generic_mean_moment w b i
    rw [meanGenericMass,hs]
    have h := facts.1.1 (fun _ => 1) (fun _ => zero_le_one)
    exact h.trans_eq facts.2.2

noncomputable def scopedPatterns {J : Type} (S : Finset J) (p : J → Prop) := open Classical in S.filter p

private theorem pattern_guard {J : Type} (S : Finset J) (p : J → Prop) : ∀ s∈scopedPatterns S p,p s := by
  classical
  intro s hs
  unfold scopedPatterns at hs
  exact (mem_filter.mp hs).2

noncomputable def evenMiddlePatterns := scopedPatterns fixedMiddlePatterns fun s => EvenFoldDegree (foldMask s).card

theorem even_pattern : ∀ s∈evenMiddlePatterns,EvenFoldDegree (foldMask s).card :=
  pattern_guard fixedMiddlePatterns _

attribute [local irreducible] evenMiddlePatterns

noncomputable def fixedEvenSeries (w : Target.Weil) :=
  ∑ s∈evenMiddlePatterns,scalarCoarsePrice w (coarseFlag (extendMiddle 0 s)) (extendMiddle 0 s)

noncomputable def completedEvenTerm (w : Target.Weil) (d : BlockDegrees) := evenDegreeRate d.1 d.2.1 d.2.2*
  completedPattern (∑ b,physicalArmCharge w b) (∑ b,physicalInvariantCharge w b) (∑ b,physicalGenericCharge w b) d

theorem patternDegrees_extend (L : ℕ) (s : Blk → MeanSupport.Coarse) :
    patternDegrees (extendMiddle L s)=patternDegrees s := by
  have hf := colourSites_extend L s (fun c => c=.fold) (by decide)
  have hm := colourSites_extend L s (fun c => c=.matching) (by decide)
  have hg := colourSites_extend L s (fun c => c=.generic) (by decide)
  simp only [patternDegrees,foldMask,matchingMask,genericMask,hf,hm,hg,card_map]

private theorem even_rate_of_pattern {J : Type} [Fintype J] (s : J → MeanSupport.Coarse) (hk : EvenFoldDegree (foldMask s).card) :
    0≤evenDegreeRate (patternDegrees s).1 (patternDegrees s).2.1 (patternDegrees s).2.2 :=
  evenDegreeRate_nonneg hk _ _

attribute [local irreducible] foldMask matchingMask genericMask scalarCoarsePrice coarseRawMonomial

/-- The marked quadratic fold and full even-fold mean have been subtracted
before allowing repeated block labels. The resulting bound involves only the
total true arm, invariant and generic prices. -/
theorem fixedEvenSeries_le_repeated (w : Target.Weil) :
    fixedEvenSeries w ≤ ∑ d∈evenMiddlePatterns.image patternDegrees,completedEvenTerm w d := by
  classical
  let W := evenMiddlePatterns
  let R (d : BlockDegrees) := evenDegreeRate d.1 d.2.1 d.2.2
  have hR (d) (hd : d∈W.image patternDegrees) : 0≤ R d := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
    exact even_rate_of_pattern s (even_pattern s hs)
  apply le_trans _ (repeated_pattern_bound W (physicalArmCharge w) (physicalInvariantCharge w) (physicalGenericCharge w)
    (fun b => (charge_positive w b).1) (fun b => (charge_positive w b).2.1) (fun b => (charge_positive w b).2.2) R hR)
  apply sum_le_sum
  intro s hs
  have hdeg := patternDegrees_extend 0 s
  have hk : EvenFoldDegree (foldMask (extendMiddle 0 s)).card := by
    rw [show (foldMask (extendMiddle 0 s)).card=(foldMask s).card from congrArg (fun d : BlockDegrees => d.1) hdeg]
    exact even_pattern s hs
  have h := actual_even_coarse_price w (extendMiddle 0 s) hk
  exact h.trans_eq (congrArg₂ (·*·) (congrArg R hdeg) (fixed_monomial w s))

end Sarkozy.RecordInduction.Selected.Repair
