module

public import Supplement.PhysicalSelectedJointMeanBooking
public import Supplement.PhysicalSelectedJointAllocation

/-! The precise multiaffine η, ζ and ρ charges on the actual matching sites of
a physical mean fibre, including generic backgrounds and degrees above the
finite lookup. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.Allocation Sarkozy.ClassData ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

def matchingMask {J : Type} [Fintype J] (σ : J → MeanSupport.Coarse) := univ.filter fun a => σ a=.matching

noncomputable def relativeMatching {L : ℕ} (w : Target.Weil) (σ : ScaleAtom L → MeanSupport.Coarse) (a : matchingMask σ) :=
  (meanMatchingResources w L a).1/(meanMatchingResources w L a).2

private theorem matchingProduct_subtype (w : Target.Weil) {L : ℕ} (σ : ScaleAtom L → MeanSupport.Coarse) (emptyQ : Bool) :
    meanMatchingProduct w L σ emptyQ=∏ a : matchingMask σ,
      ((meanMatchingResources w L a).2+if emptyQ then 0 else (meanMatchingResources w L a).1) := by
  rw [meanMatchingProduct,←prod_filter]
  exact (prod_coe_sort (matchingMask σ) _).symm

private theorem matching_active {J : Type} [Fintype J] (f : J → Bool) (σ : J → MeanSupport.Coarse)
    (fit : MeanSupport.Fits f σ) (a : J) (ha : σ a=.matching) : f a=true := by
  cases h : f a with
  | true => rfl
  | false => exact False.elim (MeanSupport.Coarse.noConfusion (ha.symm.trans ((fit a).mpr h)))

theorem coarseCount_matching {J : Type} [Fintype J] (f : J → Bool) (σ : J → MeanSupport.Coarse) (fit : MeanSupport.Fits f σ) :
    MeanSupport.coarseCount f σ .matching=(matchingMask σ).card := by
  unfold MeanSupport.coarseCount matchingMask
  apply congrArg card
  ext a
  simp only [mem_filter,mem_univ,true_and,Bool.and_eq_true_iff,beq_iff_eq]
  exact ⟨And.right,fun h => ⟨matching_active f σ fit a h,h⟩⟩

/-- Relative contributions to the matching product on a genuine assignment.
The finite improved coefficients count all matching positions including the
marked pair or singleton. -/
theorem physical_matching_coefficients (w : Target.Weil) {L : ℕ} (f : ScaleAtom L → Bool)
    (hm : MiddleSupport (activeMask f)) (σ : ScaleAtom L → MeanSupport.Coarse) (fit : MeanSupport.Fits f σ) :
    let B := meanMatchingProduct w L σ true
    let U := meanMatchingProduct w L σ false
    let z := relativeMatching w σ
    let n := (matchingMask σ).card
    0≤B ∧ B*((eta0:ℝ)*secondSum z)≤U-B ∧ B*((zeta0:ℝ)*firstSum z)≤U ∧
      (2≤n → n≤10 → B*((etaQ n:ℝ)*secondSum z)≤U-B) ∧
      (1≤n → n≤9 → B*((zetaQ n:ℝ)*firstSum z)≤U) ∧ (rhoQ:ℝ)^n*B≤U := by
  classical
  have repr (a : ↥(matchingMask σ)) : ∃ b : Blk,∃ i : Fin 33,a.val=.inl (.inr b) ∧ blockSite b=.inl i :=
    hm a.val (mem_filter.mpr ⟨mem_univ _,matching_active f σ fit _ (mem_filter.mp a.property).2⟩)
  choose b i hsite hi using repr
  let hn (a : ↥(matchingMask σ)) := blockNonempty w (b a)
  have he (a : ↥(matchingMask σ)) : meanMatchingResources w L a.val=matchingResources (b a) (i a) (hn a) := by
    rw [hsite a]
    simp only [meanMatchingResources,hi]
  have hpos (a : ↥(matchingMask σ)) : 0 < (meanMatchingResources w L a).2 := by
    rw [he a]
    exact (jointMatchingRatio (hi a) (hn a) ((root (i a)).law _ (hn a))).2.1
  have h := jointAllocations b i hi hn
  dsimp only at h
  simp_rw [←he] at h
  have hB : meanMatchingProduct w L σ true=∏ a : ↥(matchingMask σ),(meanMatchingResources w L a).2 := by
    rw [matchingProduct_subtype]
    simp only [ite_true,add_zero]
  have hU : meanMatchingProduct w L σ false=∏ a : ↥(matchingMask σ),
      ((meanMatchingResources w L a).2+(meanMatchingResources w L a).1) := by
    rw [matchingProduct_subtype]
    simp only [Bool.false_eq_true,ite_false]
  dsimp only
  rw [hB,hU]
  have hncard : Fintype.card ↥(matchingMask σ)=(matchingMask σ).card := Fintype.card_coe _
  rw [hncard] at h
  exact ⟨prod_nonneg fun a _ => (hpos a).le,h⟩

/-- A selected matching pair, singleton, or whole invariant background receives
the multiaffine constant attached to its exact coarse assignment. -/
noncomputable def paperMeanCoefficient {L : ℕ} (w : Target.Weil) (f : ScaleAtom L → Bool)
    (σ : ScaleAtom L → MeanSupport.Coarse) (c : MeanSupport.Family) : ℝ :=
  let n := (matchingMask σ).card
  let pure := MeanSupport.coarseCount f σ .generic=0
  let B := meanMatchingProduct w L σ true
  let z := relativeMatching w σ
  match c with
  | .matching => B*((if pure ∧ n≤10 then (etaQ n:ℝ) else (eta0:ℝ))*secondSum z)
  | .odd => B*((if pure ∧ n≤9 then (zetaQ n:ℝ) else (zeta0:ℝ))*firstSum z)
  | .even => (if pure ∧ n≤10 then (rhoQ:ℝ)^n else 1)*B
  | .alpha | .residual => 0

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

def meanFibreAdmissible {J : Type} [Fintype J] (f : J → Bool) (σ : J → MeanSupport.Coarse) (c : MeanSupport.Family) :=
  (c=.matching ∧ MeanSupport.coarseCount f σ .fold=0 ∧ 2≤MeanSupport.coarseCount f σ .matching) ∨ foldFamilyAdmissible f σ c

noncomputable def paperMeanFibre (left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool)
    (σ : ScaleAtom L → MeanSupport.Coarse) (c : MeanSupport.Family) := open Classical in
  if MiddleSupport (activeMask f) ∧ MeanSupport.Fits f σ ∧ meanFibreAdmissible f σ c then
    paperMeanCoefficient hW f σ c*meanCoarseEnergy U g H left L B σ
  else 0

private theorem paperMeanCoefficient_le (w : Target.Weil) {L : ℕ} (f : ScaleAtom L → Bool)
    (hm : MiddleSupport (activeMask f)) (σ : ScaleAtom L → MeanSupport.Coarse) (fit : MeanSupport.Fits f σ)
    (c : MeanSupport.Family) (hc : meanFibreAdmissible f σ c) :
    paperMeanCoefficient w f σ c ≤ meanMatchingProduct w L σ false-(if c=.matching then meanMatchingProduct w L σ true else 0) := by
  classical
  obtain ⟨hB,hη,hζ,hη',hζ',hρ⟩ := physical_matching_coefficients w f hm σ fit
  have nn := coarseCount_matching f σ fit
  rcases hc with ⟨rfl,_,h2⟩|⟨rfl,_,h1⟩|⟨rfl,_⟩
  · simp only [paperMeanCoefficient,ite_true]
    split_ifs with h
    · exact hη' (nn ▸ h2) h.2
    · exact hη
  · simp only [paperMeanCoefficient,reduceCtorEq,ite_false,sub_zero]
    split_ifs with h
    · exact hζ' (nn ▸ h1) h.2
    · exact hζ
  · simp only [paperMeanCoefficient,reduceCtorEq,ite_false,sub_zero]
    split_ifs
    · exact hρ
    · exact (mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num [rhoQ,ratioR] : 1≤(rhoQ:ℝ))) hB).trans hρ

theorem paperMeanFibre_le (left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool)
    (σ : ScaleAtom L → MeanSupport.Coarse) (c : MeanSupport.Family) :
    paperMeanFibre U g H left L B f σ c≤bookedMeanFibre U g H left L B f σ c := by
  classical
  unfold paperMeanFibre bookedMeanFibre
  by_cases ht : MiddleSupport (activeMask f) ∧ MeanSupport.Fits f σ
  · rw [ite_eq_left ht]
    by_cases hc : meanFibreAdmissible f σ c
    · rw [ite_eq_left ⟨ht.1,ht.2,hc⟩]
      have h := mul_le_mul_of_nonneg_right (paperMeanCoefficient_le hW f ht.1 σ ht.2 c hc)
        (meanCoarseEnergy_nonneg U g H left L B σ)
      by_cases hq : c=.matching ∧ MeanSupport.coarseCount f σ .fold=0 ∧ 2≤MeanSupport.coarseCount f σ .matching
      · simpa only [ite_eq_left hq,ite_eq_left hq.1] using h
      · have hf := hc.resolve_left hq
        have hn : c≠.matching := by rcases hf with ⟨rfl,_,_⟩|⟨rfl,_⟩ <;> decide
        simpa only [ite_eq_right hq,ite_eq_left hf,ite_eq_right hn,sub_zero] using h
    · have hn : ¬(MiddleSupport (activeMask f) ∧ MeanSupport.Fits f σ ∧ meanFibreAdmissible f σ c) := fun e => hc e.2.2
      rw [ite_eq_right hn,ite_eq_right (fun h => hc (Or.inl h)),ite_eq_right (fun h => hc (Or.inr h))]
  · have hn : ¬(MiddleSupport (activeMask f) ∧ MeanSupport.Fits f σ ∧ meanFibreAdmissible f σ c) := fun e => ht ⟨e.1,e.2.1⟩
    rw [ite_eq_right hn,ite_eq_right ht]

end Sarkozy.RecordInduction.Selected.Repair
