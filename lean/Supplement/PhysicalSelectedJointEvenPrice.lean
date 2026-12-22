module

public import Supplement.PhysicalSelectedJointEvenWeights

/-! Before repeating any labels, every even-fold physical word is bounded
by a nonnegative coefficient of its three letter counts times a site monomial. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.BlockSpecPaper Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.Allocation Sarkozy.ClassData
  Sarkozy.FirstStagePaper Sarkozy.PartVRecords Sarkozy.MiddleComparison Sarkozy.MeanCredit2 Sarkozy.PaperNumbers ChosenMiddle
  Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.Functional

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

def genericMask {J : Type} [Fintype J] (s : J → MeanSupport.Coarse) := univ.filter fun a => s a=.generic

private theorem generic_degree {J : Type} [Fintype J] (s : J → MeanSupport.Coarse) :
    MeanSupport.coarseCount (coarseFlag s) s .generic=(genericMask s).card := by
  apply congrArg card
  ext a
  cases h : s a <;> simp [coarseFlag,genericMask,h]

theorem three_degrees {J : Type} [Fintype J] [DecidableEq J] (s : J → MeanSupport.Coarse) :
    (coarseSites s).card=(foldMask s).card+(matchingMask s).card+(genericMask s).card := by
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
  rw [eq,card_union_of_disjoint hg,card_union_of_disjoint hd]

private theorem even_core {J : Type} [Fintype J] (z : J → ℝ) {k : ℕ} (hk : EvenFoldDegree k) (n : ℕ) (p : Bool) :
    scalarGrossShape z k n=(pureFoldCostQ k:ℝ) ∧ selectedMeanShape z k n p=((sigmaQ^k*rhoMeanQ p n:ℚ):ℝ) := by
  have h₀ : k≠0 := by rcases hk with h|h|h <;> omega
  have ho : ¬OddFoldDegree k := by unfold EvenFoldDegree at hk;unfold OddFoldDegree;omega
  simp only [scalarGrossShape,selectedMeanShape,h₀,ho,hk,false_and,ite_false,ite_true,zero_add,and_self]

private theorem raw_fold_nonneg (w : Target.Weil) {L : ℕ} (s : ScaleAtom L → MeanSupport.Coarse) : 0 ≤ foldRawPrice w s :=
  prod_nonneg fun a _ => ite_nonneg (meanResources_order w L a).1 zero_le_one

private theorem raw_matching_nonneg (w : Target.Weil) {L : ℕ} (s : ScaleAtom L → MeanSupport.Coarse) :
    0 ≤ meanMatchingProduct w L s true := by
  unfold meanMatchingProduct
  simp only [ite_true,add_zero]
  exact prod_nonneg fun a _ => ite_nonneg ((meanResources_order w L a).2.1.trans (meanResources_order w L a).2.2) zero_le_one

/-- All generic sites may join the outside E-add discount. Each receives
a factor at most one, since its true generic mass was already factored. -/
private theorem quadratic_polar_lower (w : Target.Weil) {L : ℕ} (s : ScaleAtom L → MeanSupport.Coarse) (g m : ℕ) :
    ((4/(hStar:ℝ)^2)*rH^((matchingMask s).card+g)/(m:ℝ))*rawMeanPrice w s ≤
      (4/(hStar:ℝ)^2*foldRawPrice w s*polarMatchingProduct w s)/(m:ℝ) := by
  let n := (matchingMask s).card
  have h₁ : rH^(n+g)≤rH^n := by
    rw [pow_add]
    exact mul_le_of_le_one_right (pow_nonneg outsideShare_bounds.1 _) (pow_le_one₀ outsideShare_bounds.1 outsideShare_bounds.2)
  have h₂ := (mul_le_mul_of_nonneg_right h₁ (raw_matching_nonneg w s)).trans (polarMatchingProduct_ge_share w s)
  have hp : 0 ≤ 4/(hStar:ℝ)^2*foldRawPrice w s := mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (raw_fold_nonneg w s)
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hp) (Nat.cast_nonneg m)
  unfold rawMeanPrice
  change _ ≤ (4/(hStar:ℝ)^2*foldRawPrice w s*polarMatchingProduct w s)/(m:ℝ)
  convert h using 1
  dsimp only [n]
  ring

local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail

private theorem mass_product_nonneg (w : Target.Weil) {L : ℕ} (s : ScaleAtom L → MeanSupport.Coarse) :
    0 ≤ ∏ a∈activeMask (coarseFlag s),scalarSiteFactor w s a := by
  let j : ScaleAtom L → Fin 2 := fun _ => 0
  let t : PhysicalMeanWord L := (coarseFlag s,s,j)
  have h := mul_nonneg (physicalDiagramMass_nonneg w L t) (zero_le_one.trans (one_le_physicalDiagramStep L t))
  change 0 ≤ (∏ a∈activeMask (coarseFlag s),meanOrientationMass w s a)*((Sarkozy.Structured.stepR (mods L) (activeMask (coarseFlag s)) 1:ℕ):ℝ)^decay at h
  rwa [stepR_rpow_eq_prod_coprime _ (crtModuli_pairwise blocks (paper_pairwise L)),←prod_mul_distrib] at h

noncomputable def coarseRawMonomial (w : Target.Weil) {L : ℕ} (s : ScaleAtom L → MeanSupport.Coarse) :=
  (2:ℝ)^((foldMask s).card+(matchingMask s).card)*rawMeanPrice w s*∏ a∈activeMask (coarseFlag s),scalarSiteFactor w s a

theorem actual_even_coarse_price (w : Target.Weil) {L : ℕ} (s : ScaleAtom L → MeanSupport.Coarse)
    (hk : EvenFoldDegree (foldMask s).card) :
    scalarCoarsePrice w (coarseFlag s) s ≤
      evenDegreeRate (foldMask s).card (matchingMask s).card (genericMask s).card*coarseRawMonomial w s := by
  let k := (foldMask s).card
  let n := (matchingMask s).card
  let g := (genericMask s).card
  let hα : ℝ := (4/(hStar:ℝ)^2)*rH^(n+g)/((k+n+g).choose 2:ℝ)
  let p := decide (g=0)
  have he := even_core (relativeMatching w s) hk n p
  have hg : meanPureMask (coarseFlag s) s=p := by rw [meanPureMask,generic_degree]
  have hm : (activeMask (coarseFlag s)).card=k+n+g := by rw [mask_of_flag,three_degrees]
  have hpolar : (if k=2 then hα else 0)*rawMeanPrice w s ≤
      (if k=2 then (4/(hStar:ℝ)^2*foldRawPrice w s*polarMatchingProduct w s)/((k+n+g).choose 2:ℝ) else 0) := by
    split_ifs with h
    · exact quadratic_polar_lower w s g _
    · rw [zero_mul]
  have hcoef : scalarResidualCoefficient w (coarseFlag s) s ≤ evenDegreeRate k n g*rawMeanPrice w s := by
    rw [scalarResidualCoefficient,commonMeanRate_eq_scalar w _ s ((fitting_iff_flag ..).mpr rfl),hm,hg,he.1,he.2]
    change 63*rawMeanPrice w s*(pureFoldCostQ k:ℝ)-((if k=2 then _ else 0)+rawMeanPrice w s*((sigmaQ^k*rhoMeanQ p n:ℚ):ℝ)) ≤
      ((63*(pureFoldCostQ k:ℝ)-((sigmaQ^k*rhoMeanQ p n:ℚ):ℝ))-(if k=2 then hα else 0))*rawMeanPrice w s
    linarith only [hpolar]
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef (pow_nonneg (by norm_num : 0≤(2:ℝ)) (k+n)))
    (mass_product_nonneg w s)
  change (2:ℝ)^(k+n)*scalarResidualCoefficient w (coarseFlag s) s*_ ≤ evenDegreeRate k n g*((2:ℝ)^(k+n)*rawMeanPrice w s*_)
  exact h.trans_eq (by ring)

end Sarkozy.RecordInduction.Selected.Repair
