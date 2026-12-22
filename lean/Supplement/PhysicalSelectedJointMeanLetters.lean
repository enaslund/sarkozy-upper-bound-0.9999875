module

public import Supplement.PhysicalSelectedJointSingletonSite
public import Supplement.PhysicalSelectedJointTags

/-! Resolve the genuine positive mean increment into the five records of
§24a at each middle site. The two side records dominate the allocated fold
and matching diagonals in the reserved cut. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.Labellings Sarkozy.MiddleRecords
  Sarkozy.SignedComponents Sarkozy.MiddleComparison Sarkozy.MiddleRefinement Sarkozy.PaperNumbers Sarkozy.SignedDecomp Sarkozy.ClassData

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

/-- The five positive summands at a middle block and the retained increment at other atoms. -/
inductive MeanLetter | eadd | gpol | hdiag | fold | matching | other deriving DecidableEq

instance : Fintype MeanLetter where
  elems := {.eadd,.gpol,.hdiag,.fold,.matching,.other}
  complete j := by cases j <;> decide

theorem sum_meanLetter {Y : Type} [AddCommMonoid Y] (f : MeanLetter → Y) :
    ∑ j,f j = f .eadd+f .gpol+f .hdiag+f .fold+f .matching+f .other := by
  change ∑ j∈({.eadd,.gpol,.hdiag,.fold,.matching,.other} : Finset MeanLetter),f j=_
  simp [add_assoc]

private theorem actual_env_positive {X : Type} [Fintype X] [DecidableEq X] (F : MiddleFieldLaws X) (t : PType) (j : t.Pat) :
    reservedCut.Positive (env F (true,⟨t,j⟩)) := by
  rw [middle_diagonal_eq]
  apply EnvelopesPaper.positive_of_nonneg_diagonal
  · intro f hf
    rw [←FiniteLaw.expect_eq_signedIntegral]
    exact Finset.sum_nonneg fun z _ => mul_nonneg ((middleDiagonal F (true,⟨t,j⟩)).nonneg z) (hf z)
  · exact isDiagonalAt_emit _ _ _ (fun _ => rfl)

noncomputable def actualMeanLetter (w : Target.Weil) (b : Blk) (i : Fin 33) : MeanLetter → SlotMeasure (PartV.BlockLabel (primes b)) :=
  let hn := blockNonempty w b
  let D := jointFrame b i hn
  let k := sideCoefL D (jointReplacements b i hn (physicalFolds w b)) (side i) (side i)
  fun t => match t with
  | .eadd => D.P⁻¹ • D.Eadd
  | .gpol => D.P⁻¹ • D.Gpol
  | .hdiag => D.P⁻¹ • D.Hdiag
  | .fold => ∑ j : Fin 2,k (.inl j) • sideRec D (.inl j)
  | .matching => ∑ j : Fin 2,k (.inr j) • sideRec D (.inr j)
  | .other => 0

/-- The two allocations placed on the actual side tags. Every Gram tag keeps its entire measure. -/
noncomputable def allocatedMeanLetter (w : Target.Weil) (b : Blk) (i : Fin 33) : MeanLetter → SlotMeasure (PartV.BlockLabel (primes b)) :=
  let hn := blockNonempty w b
  let D := jointFrame b i hn
  let α := (matchingResources b i hn).1
  fun t => match t with
  | .fold => ∑ j : Fin 2,((sigmaQ:ℝ)*α) • env D.F (true,⟨.D,foldPat j⟩)
  | .matching => α • jointMatchingDiag b i hn univ
  | j => actualMeanLetter w b i j

/-- The sum of the E-add and H tags is exactly β times the two matching diagonals. -/
theorem mean_invariant_matching (w : Target.Weil) (b : Blk) (i : Fin 33) :
    actualMeanLetter w b i .eadd + actualMeanLetter w b i .hdiag =
      (matchingResources b i (blockNonempty w b)).2 • jointMatchingDiag b i (blockNonempty w b) univ := by
  let D := jointFrame b i (blockNonempty w b)
  change D.P⁻¹ • D.Eadd+D.P⁻¹ • D.Hdiag=_
  rw [←smul_add]
  exact jointMatchingT_eq b i _

theorem allocatedMeanLetter_positive (w : Target.Weil) {b : Blk} {i : Fin 33} (hs : blockSite b=.inl i) (t : MeanLetter) :
    reservedCut.Positive (allocatedMeanLetter w b i t) := by
  let hn := blockNonempty w b
  let D := jointFrame b i hn
  have hr : 3<D.b := by
    change 3<(blockLeast b:ℝ)
    exact_mod_cast (by have h := two_pow_24_le_blockLeast b; omega : 3<blockLeast b)
  have hf := pieceInputs_nonneg i
  have pos := D.records_reserved_positive (add_nonneg hf.2.2.1 hf.2.2.2.2.1) hr
  have scale := inv_nonneg.mpr D.P_pos.le
  have ha := (jointMatchingRatio hs hn ((root i).law _ hn)).1.le
  cases t with
  | eadd => exact pos.2.2.1.smul scale
  | gpol => exact pos.2.2.2.1.smul scale
  | hdiag => exact pos.2.2.2.2.1.smul scale
  | fold =>
    apply ReflectionCut.Positive.sum
    exact fun j _ => (actual_env_positive D.F .D (foldPat j)).smul (mul_nonneg (by norm_num [sigmaQ]) ha)
  | matching => exact (ReflectionCut.Positive.sum _ (fun j _ => D.diag_positive .S j)).smul ha
  | other => exact Variance.positive_zero _

theorem allocatedMeanLetter_below (w : Target.Weil) {b : Blk} {i : Fin 33} (hs : blockSite b=.inl i) (t : MeanLetter) :
    reservedCut.Below (allocatedMeanLetter w b i t) (actualMeanLetter w b i t) := by
  let hn := blockNonempty w b
  let D := jointFrame b i hn
  let C := physicalFolds w b
  let R := jointReplacements b i hn C
  let k := sideCoefL D R (side i) (side i)
  let α := (matchingResources b i hn).1
  cases t with
  | eadd | gpol | hdiag | other => exact below_refl _ _
  | fold =>
    change reservedCut.Positive ((∑ j : Fin 2,k (.inl j) • sideRec D (.inl j))-
      ∑ j : Fin 2,((sigmaQ:ℝ)*α) • env D.F (true,⟨.D,foldPat j⟩))
    rw [←sum_sub_distrib]
    exact ReflectionCut.Positive.sum _ (fun j _ => jointFoldK_below hs hn C j)
  | matching => exact jointMatchingQ_below b i hn C univ

theorem actualMeanLetter_positive (w : Target.Weil) {b : Blk} {i : Fin 33} (hs : blockSite b=.inl i) (t : MeanLetter) :
    reservedCut.Positive (actualMeanLetter w b i t) := by
  have h := (allocatedMeanLetter_positive w hs t).add (allocatedMeanLetter_below w hs t)
  rwa [add_sub_cancel] at h

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
