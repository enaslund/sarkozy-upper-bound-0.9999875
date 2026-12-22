module

public import Supplement.PhysicalSelectedJointMeanDiagonalUpper

/-! The polarized-pair family on exactly the matching, fold and generic
diagonals that occur in the remaining three mean families. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.Allocation Sarkozy.ClassData
  Sarkozy.MiddleRefinement Sarkozy.MiddleComparison Sarkozy.SignedComponents Sarkozy.Labellings Sarkozy.SignedDecomp
  Sarkozy.PaperNumbers ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail

private theorem sum_coarse {Y : Type} [AddCommMonoid Y] (p : MeanSupport.Coarse → Y) :
    (∑ c,p c)=p .inactive+p .generic+p .matching+p .fold := by
  change ∑ c∈({.inactive,.generic,.matching,.fold} : Finset MeanSupport.Coarse),p c=_
  simp [add_assoc]

noncomputable def meanAddWeight (w : Target.Weil) (L : ℕ) : ScaleAtom L → ℝ
  | .inl (.inr b) => match blockSite b with
    | .inl i => let D := jointFrame b i (blockNonempty w b)
                D.P⁻¹*(D.W.v .D*D.r^2)
    | .inr _ => 0
  | .inl (.inl _) | .inr _ => 0

/-- At a marked fold the coefficient is 2α/H*. Beyond the marked pair,
the original E-add coefficient pays each matching, while G is left at its
physical mass. -/
noncomputable def polarSiteWeight {L : ℕ} (w : Target.Weil) (f : ScaleAtom L → Bool) (T : Finset (ScaleAtom L))
    (a : ScaleAtom L) (c : MeanSupport.Coarse) : ℝ :=
  if a∈T then (if c=.fold then 2*(meanMatchingResources w L a).1/(hStar:ℝ) else 0)
  else if f a then match c with
    | .generic => 1
    | .matching => meanAddWeight w L a
    | _ => 0
  else if c=.inactive then 1 else 0

private theorem matching_add_measure (w : Target.Weil) (L : ℕ) (b : Blk) (i : Fin 33) (hs : blockSite b=.inl i) :
    let D := jointFrame b i (blockNonempty w b)
    let a : ScaleAtom L := .inl (.inr b)
    D.P⁻¹ • D.Eadd = meanAddWeight w L a • ∑ j : Fin 2,meanNativeDiagonal w L false j a := by
  intro D a
  have eq (j : Fin 2) : D.diag .S j=meanNativeDiagonal w L false j a := by
    simp only [a,meanNativeDiagonal,hs,Bool.false_eq_true,ite_false]
    exact (matchingSide_eq_diag b i (blockNonempty w b) j).symm
  change D.P⁻¹ • ((D.W.v .D*D.r^2) • (D.diag .S 0+D.diag .S 1))=_
  rw [smul_smul,Fin.sum_univ_two,eq 0,eq 1]
  simp only [a,meanAddWeight,hs]
  rfl

private theorem energy_sum_records {J : Type} [Fintype J] [DecidableEq J] {X : J → Type} [∀ a,Fintype (X a)] [∀ a,DecidableEq (X a)]
    {T : Type} [Fintype T] (M : ∀ a,SlotMeasure (X a)) (c : J → T → ℝ)
    (Q : ∀ a,T → Fin 2 → SlotMeasure (X a)) (F : (∀ a,X a) → ℝ)
    (h : ∀ a,M a=∑ t,c a t • ∑ j,Q a t j) :
    diagonalIntegral (tensorLaw M) F=∑ σ : J → T,(∏ a,c a (σ a))*
      ∑ j : J → Fin 2,diagonalIntegral (tensorLaw (fun a => Q a (σ a) (j a))) F := by
  rw [funext h,tensorLaw_sum]
  change (∑ σ : J → T,tensorLaw (fun a => c a (σ a) • ∑ j,Q a (σ a) j)) _=_
  rw [LinearMap.sum_apply]
  exact sum_congr rfl fun σ _ => oriented_energy_sum_factors _ _ _ F fun _ => rfl

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

private theorem polarSiteExpansion (left : Bool) (L : ℕ) (f : ScaleAtom L → Bool) (hm : MiddleSupport (activeMask f))
    (T : Finset (ScaleAtom L)) (hT : T⊆activeMask f) (a : ScaleAtom L) :
    onBlocks T (meanPolarRecord hW true L) (meanPolarOutside U g H left L f) a=
      ∑ c,polarSiteWeight hW f T a c • ∑ j,meanOrientedRecord U g H left L a c j := by
  classical
  rw [sum_coarse]
  by_cases ht : a∈T
  · obtain ⟨b,i,rfl,hs⟩ := hm a (hT ht)
    simp only [onBlocks,ht,ite_true,meanPolarRecord,hs,polarSiteWeight,reduceCtorEq,ite_false,zero_smul,zero_add,
      meanMatchingResources,meanOrientedRecord,meanNativeDiagonal,restoredFold]
  · by_cases hf : f a=true
    · obtain ⟨b,i,rfl,hs⟩ := hm a (mem_filter.mpr ⟨mem_univ _,hf⟩)
      rw [show onBlocks T (meanPolarRecord hW true L) (meanPolarOutside U g H left L f) (.inl (.inr b)) =
        meanPolarOutside U g H left L f (.inl (.inr b)) from ite_eq_right ht]
      simp only [meanPolarOutside,hf,ite_true,polarSiteWeight,ht,ite_false,zero_smul,zero_add,one_smul,add_zero,
        meanOrientedRecord,Finset.sum_ite_eq',mem_univ,selectedMeanLetter,hs,ite_true,Bool.false_eq_true,allocatedMeanLetter]
      let D := jointFrame b i (blockNonempty hW b)
      have e := matching_add_measure hW L b i hs
      change D.P⁻¹ • D.Eadd+D.P⁻¹ • D.Gpol=D.P⁻¹ • D.Gpol+_
      rw [e,add_comm]
    · simp only [onBlocks,ht,ite_false,meanPolarOutside,hf,polarSiteWeight,ite_true,reduceCtorEq,zero_smul,add_zero,
        one_smul,meanOrientedRecord,Finset.sum_ite_eq',mem_univ]

/-- A chosen marked pair uses exactly the same normalized oriented energies
as the matching and odd/even folded allocations. -/
theorem physical_polar_common_diagonals (left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool)
    (hm : MiddleSupport (activeMask f)) (T : Finset (ScaleAtom L)) (hT : T⊆activeMask f) :
    restoredPairValue U g H left L B f T=
      ∑ σ : ScaleAtom L → MeanSupport.Coarse,(∏ a,polarSiteWeight hW f T a (σ a))*
        ∑ j : ScaleAtom L → Fin 2,meanOrientedEnergy U g H left L B σ j :=
  energy_sum_records _ _ _ _ (polarSiteExpansion U g H left L f hm T hT)

end Sarkozy.RecordInduction.Selected.Repair
