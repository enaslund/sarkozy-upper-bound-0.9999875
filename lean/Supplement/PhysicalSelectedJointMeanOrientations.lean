module

public import Supplement.PhysicalSelectedJointMeanCoefficients
public import Supplement.PhysicalSelectedJointFilledMatching

/-! The separate, normalized comparison diagonals in the §24a mean fibre.
Each fold position supplies σα, and each orientation is the actual emitted
two-layer half marginal at the reserved cut. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.Allocation Sarkozy.ClassData
  Sarkozy.MiddleRefinement Sarkozy.MiddleComparison Sarkozy.SignedComponents Sarkozy.Labellings Sarkozy.SignedDecomp ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail

/-- The reserved diagonal of a selected fold or matching arm. -/
noncomputable def meanNativeDiagonal (w : Target.Weil) (L : ℕ) (folded : Bool) (j : Fin 2) :
    (a : ScaleAtom L) → TheoremCBlock.AtomMeasure paperM0 blocks paperTail L a
  | .inl (.inr b) => match blockSite b with
    | .inl i => let F := (jointFrame b i (blockNonempty w b)).F
                if folded then env F (true,⟨.D,foldPat j⟩) else env F (true,⟨.S,j⟩)
    | .inr _ => 0
  | .inl (.inl _) | .inr _ => 0

noncomputable def meanFoldFactor (w : Target.Weil) {L : ℕ} (σ : ScaleAtom L → MeanSupport.Coarse) (a : ScaleAtom L) :=
  if σ a=.fold then (sigmaQ:ℝ)*(meanMatchingResources w L a).1 else 1

private theorem emitted_diagonal_positive {X : Type} [Fintype X] [DecidableEq X] (F : MiddleFieldLaws X)
    (t : PType) (j : t.Pat) : reservedCut.Positive (env F (true,⟨t,j⟩)) := by
  rw [middle_diagonal_eq]
  apply EnvelopesPaper.positive_of_nonneg_diagonal
  · intro f hf
    rw [←FiniteLaw.expect_eq_signedIntegral]
    exact Finset.sum_nonneg fun z _ => mul_nonneg ((middleDiagonal F (true,⟨t,j⟩)).nonneg z) (hf z)
  · exact Sarkozy.PartVRecords.isDiagonalAt_emit (F.two t.field) (middleDiagonalEmission t j) reservedCut (fun _ => rfl)

theorem meanNativeDiagonal_positive (w : Target.Weil) (L : ℕ) (folded : Bool) (j : Fin 2) (a : ScaleAtom L) :
    reservedCut.Positive (meanNativeDiagonal w L folded j a) := by
  rcases a with (q|b)|k
  · exact Variance.positive_zero _
  · cases hs : blockSite b with
    | inr i => simpa only [meanNativeDiagonal,hs] using (Variance.positive_zero (Y:=PartV.BlockLabel (primes b)) reservedCut)
    | inl i =>
      let F := (jointFrame b i (blockNonempty w b)).F
      simp only [meanNativeDiagonal,hs]
      cases folded with
      | true => exact emitted_diagonal_positive F .D (foldPat j)
      | false => exact emitted_diagonal_positive F .S j
  · exact Variance.positive_zero _

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

noncomputable def meanOrientedRecord (left : Bool) (L : ℕ) (a : ScaleAtom L) (c : MeanSupport.Coarse) (j : Fin 2) :=
  match c with
  | .inactive => if j=0 then (productionData H).R.law paperTail L a else 0
  | .generic => if j=0 then selectedMeanLetter U g H true left L a .gpol else 0
  | .matching => meanNativeDiagonal hW L false j a
  | .fold => meanNativeDiagonal hW L true j a

noncomputable def meanOrientedEnergy (left : Bool) (L : ℕ) (B : Finset ℤ) (σ : ScaleAtom L → MeanSupport.Coarse)
    (j : ScaleAtom L → Fin 2) :=
  diagonalIntegral (tensorLaw fun a => meanOrientedRecord U g H left L a (σ a) (j a)) (Fₗ L B)

theorem meanOrientedEnergy_nonneg (left : Bool) (L : ℕ) (B : Finset ℤ) (σ : ScaleAtom L → MeanSupport.Coarse)
    (j : ScaleAtom L → Fin 2) : 0 ≤ meanOrientedEnergy U g H left L B σ j := by
  apply energy_nonneg_of_positive reservedCut
  intro a
  cases hσ : σ a with
  | matching => exact meanNativeDiagonal_positive hW L false (j a) a
  | fold => exact meanNativeDiagonal_positive hW L true (j a) a
  | generic =>
    simp only [meanOrientedRecord]
    split_ifs <;> first | exact selectedMeanLetter_pos U g H true left L a .gpol | exact Variance.positive_zero _
  | inactive =>
    simp only [meanOrientedRecord]
    split_ifs <;> first | exact (productionData H).law_positive (Or.inr (Or.inr rfl)) L a | exact Variance.positive_zero _

private theorem meanSite_matching {L : ℕ} (σ : ScaleAtom L → MeanSupport.Coarse) {a : ScaleAtom L}
    (hs : σ a≠.inactive) (f : ScaleAtom L → Bool) (hm : MiddleSupport (activeMask f)) (fit : MeanSupport.Fits f σ) :
    ∃ b : Blk,∃ i : Fin 33,a=.inl (.inr b) ∧ blockSite b=.inl i := by
  apply hm
  apply mem_filter.mpr ∘ And.intro (mem_univ a)
  cases h : f a with
  | true => rfl
  | false => exact False.elim (hs ((fit a).mpr h))

theorem mean_coarse_site (left : Bool) (L : ℕ) (f : ScaleAtom L → Bool) (hm : MiddleSupport (activeMask f))
    (σ : ScaleAtom L → MeanSupport.Coarse) (fit : MeanSupport.Fits f σ) (a : ScaleAtom L) :
    meanCoarseRecord U g H left L a (σ a) = meanFoldFactor hW σ a • ∑ j,meanOrientedRecord U g H left L a (σ a) j := by
  classical
  cases he : σ a with
  | inactive | generic =>
    simp only [meanFoldFactor,he,reduceCtorEq,ite_false,one_smul,meanCoarseRecord,meanOrientedRecord]
    simp
  | matching =>
    obtain ⟨b,i,rfl,hs⟩ := meanSite_matching σ (fun h => MeanSupport.Coarse.noConfusion (he.symm.trans h)) f hm fit
    simp only [meanCoarseRecord,meanFoldFactor,he,reduceCtorEq,ite_false,one_smul,meanMatchingUnit,hs,
      meanOrientedRecord,meanNativeDiagonal,Bool.false_eq_true,jointMatchingDiag]
    apply sum_congr rfl
    intro j _
    exact (matchingSide_eq_diag b i (blockNonempty hW b) j).symm
  | fold =>
    obtain ⟨b,i,rfl,hs⟩ := meanSite_matching σ (fun h => MeanSupport.Coarse.noConfusion (he.symm.trans h)) f hm fit
    simp only [meanCoarseRecord,meanFoldFactor,he,ite_true,selectedMeanLetter,hs,allocatedMeanLetter,
      meanMatchingResources,meanOrientedRecord,meanNativeDiagonal,Finset.smul_sum]

theorem oriented_energy_sum_factors {J : Type} [Fintype J] [DecidableEq J] {X : J → Type} [∀ a,Fintype (X a)] [∀ a,DecidableEq (X a)]
    (M : ∀ a,SlotMeasure (X a)) (c : J → ℝ) (Q : ∀ a,Fin 2 → SlotMeasure (X a)) (F : (∀ a,X a) → ℝ)
    (h : ∀ a,M a=c a • ∑ j,Q a j) :
    diagonalIntegral (tensorLaw M) F=(∏ a,c a)*∑ j : J → Fin 2,diagonalIntegral (tensorLaw (fun a => Q a (j a))) F := by
  rw [funext h,tensorLaw_smul,tensorLaw_sum]
  simp only [diagonalIntegral,multilinearIntegral,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul]

/-- The fold multipliers factor outside, with one copy of every oriented
energy. Reference and generic positions have one allowed orientation. -/
theorem physical_mean_oriented_diagonals (left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool)
    (hm : MiddleSupport (activeMask f)) (σ : ScaleAtom L → MeanSupport.Coarse) (fit : MeanSupport.Fits f σ) :
    meanCoarseEnergy U g H left L B σ=(∏ a,meanFoldFactor hW σ a)*
      ∑ j : ScaleAtom L → Fin 2,meanOrientedEnergy U g H left L B σ j := by
  exact oriented_energy_sum_factors _ _ _ _ (mean_coarse_site U g H left L f hm σ fit)

/-- On any admitted word the same oriented diagrams and the physical
fold monomial carry the scalar, irrespective of which matching input was marked. -/
theorem paperMeanFibre_oriented (left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool)
    (hm : MiddleSupport (activeMask f)) (σ : ScaleAtom L → MeanSupport.Coarse) (fit : MeanSupport.Fits f σ)
    (c : MeanSupport.Family) (hc : meanFibreAdmissible f σ c) :
    paperMeanFibre U g H left L B f σ c=
      ∑ j : ScaleAtom L → Fin 2,(paperMeanCoefficient hW f σ c*(∏ a,meanFoldFactor hW σ a))*
        meanOrientedEnergy U g H left L B σ j := by
  classical
  rw [paperMeanFibre,ite_eq_left ⟨hm,fit,hc⟩,physical_mean_oriented_diagonals U g H left L B f hm σ fit,
    ←mul_assoc,mul_sum]

end Sarkozy.RecordInduction.Selected.Repair
