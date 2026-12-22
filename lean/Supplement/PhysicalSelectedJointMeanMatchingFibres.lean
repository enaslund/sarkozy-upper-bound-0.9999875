module

public import Supplement.PhysicalSelectedJointMeanSupport
public import Supplement.PhysicalSelectedJointMeanFibres
public import Supplement.PhysicalSelectedJointRootProducts

/-! The matching-tag energies of a genuine middle assignment factor as
explicit products of α or β times a single common diagonal energy. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.MiddleRefinement ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail

noncomputable def meanMatchingUnit (w : Target.Weil) (L : ℕ) :
    (a : ScaleAtom L) → TheoremCBlock.AtomMeasure paperM0 blocks paperTail L a
  | .inl (.inr b) => match blockSite b with
    | .inl i => jointMatchingDiag b i (blockNonempty w b) univ
    | .inr _ => 0
  | .inl (.inl _) | .inr _ => 0

noncomputable def meanMatchingResources (w : Target.Weil) (L : ℕ) : ScaleAtom L → ℝ × ℝ
  | .inl (.inr b) => match blockSite b with
    | .inl i => matchingResources b i (blockNonempty w b)
    | .inr _ => (0,0)
  | .inl (.inl _) | .inr _ => (0,0)

/-- Product of β when the Q-set is empty, or of β+α when Q is permitted. -/
noncomputable def meanMatchingProduct (w : Target.Weil) (L : ℕ) (σ : ScaleAtom L → MeanSupport.Coarse) (emptyQ : Bool) :=
  ∏ a,if σ a=.matching then (meanMatchingResources w L a).2+(if emptyQ then 0 else (meanMatchingResources w L a).1) else 1

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

noncomputable def meanCoarseRecord (left : Bool) (L : ℕ) (a : ScaleAtom L) :
    MeanSupport.Coarse → TheoremCBlock.AtomMeasure paperM0 blocks paperTail L a
  | .inactive => (productionData H).R.law paperTail L a
  | .generic => selectedMeanLetter U g H true left L a .gpol
  | .fold => selectedMeanLetter U g H true left L a .fold
  | .matching => meanMatchingUnit hW L a

noncomputable def meanCoarseEnergy (left : Bool) (L : ℕ) (B : Finset ℤ) (σ : ScaleAtom L → MeanSupport.Coarse) :=
  diagonalIntegral (tensorLaw fun a => meanCoarseRecord U g H left L a (σ a)) (Fₗ L B)

theorem meanCoarseEnergy_nonneg (left : Bool) (L : ℕ) (B : Finset ℤ) (σ : ScaleAtom L → MeanSupport.Coarse) :
    0 ≤ meanCoarseEnergy U g H left L B σ := by
  apply energy_nonneg_of_positive reservedCut
  intro a
  cases hσ : σ a with
  | inactive => exact (productionData H).law_positive (Or.inr (Or.inr rfl)) L a
  | generic => exact selectedMeanLetter_pos U g H true left L a .gpol
  | fold => exact selectedMeanLetter_pos U g H true left L a .fold
  | matching =>
    change reservedCut.Positive (meanMatchingUnit hW L a)
    rcases a with (q|b)|j
    · exact Variance.positive_zero _
    · cases hs : blockSite b with
      | inr i => simpa only [meanMatchingUnit,hs] using (Variance.positive_zero (Y:=PartV.BlockLabel (primes b)) reservedCut)
      | inl i =>
        simp only [meanMatchingUnit,hs]
        exact ReflectionCut.Positive.sum _ fun j _ => (jointFrame b i (blockNonempty hW b)).diag_positive .S j
    · exact Variance.positive_zero _

/-- Both evaluations have exactly the same outside generic, folded and
reference measures. Thus subtraction prices only the nonempty matching Q set. -/
theorem physical_matching_fibre (left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool)
    (hm : MiddleSupport (univ.filter fun a => f a=true)) (σ : ScaleAtom L → MeanSupport.Coarse) (fit : MeanSupport.Fits f σ)
    (emptyQ : Bool) :
    MeanSupport.fibreSum ((productionData H).R.law paperTail L) (selectedMeanLetter U g H true left L) f σ emptyQ (Fₗ L B)=
      meanMatchingProduct hW L σ emptyQ*meanCoarseEnergy U g H left L B σ := by
  classical
  let p := selectedMeanLetter U g H true left L
  let μ := (productionData H).R.law paperTail L
  let co (a : ScaleAtom L) := if σ a=.matching then (meanMatchingResources hW L a).2+(if emptyQ then 0 else (meanMatchingResources hW L a).1) else 1
  let M (a : ScaleAtom L) := meanCoarseRecord U g H left L a (σ a)
  have s (a) : (∑ t∈univ.filter (MeanSupport.room f σ emptyQ a),MeanSupport.letterAt μ p f a t)=co a • M a := by
    rw [MeanSupport.sum_room μ p f σ fit emptyQ a]
    cases he : σ a with
    | inactive | generic | fold => simp only [co,M,he,reduceCtorEq,ite_false,one_smul];rfl
    | matching =>
      have hf : f a=true := by
        cases hh : f a with
        | false => exact False.elim (MeanSupport.Coarse.noConfusion (he.symm.trans ((fit a).mpr hh)))
        | true => rfl
      obtain ⟨b,i,rfl,hs⟩ := hm a (mem_filter.mpr ⟨mem_univ _,hf⟩)
      let hn := blockNonempty hW b
      let α := (matchingResources b i hn).1
      let β := (matchingResources b i hn).2
      let unit := jointMatchingDiag b i hn univ
      have eq := mean_invariant_matching hW b i
      change actualMeanLetter hW b i .eadd+actualMeanLetter hW b i .hdiag=β • unit at eq
      simp only [p,selectedMeanLetter,hs,ite_true,co,M,he,meanCoarseRecord,meanMatchingUnit,meanMatchingResources]
      change actualMeanLetter hW b i .eadd+actualMeanLetter hW b i .hdiag+(if emptyQ then 0 else α • unit)=
        (β+(if emptyQ then 0 else α)) • unit
      rw [eq,add_smul]
      cases emptyQ <;> simp
  rw [MeanSupport.fibre_eq]
  change diagonalIntegral (tensorLaw (fun a => ∑ t∈univ.filter (MeanSupport.room f σ emptyQ a),MeanSupport.letterAt μ p f a t)) _=_
  rw [funext s,tensorLaw_smul]
  rfl

end Sarkozy.RecordInduction.Selected.Repair
