module

public import Supplement.PhysicalSelectedFiniteUpperMiddleExcessMoments

/-! Both true middle CP4 comparison packets retain the published unit
moment after subtracting exactly the raw physical skews. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.Variance
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.Labellings Sarkozy.MiddleRecords
  Sarkozy.SignedComponents Sarkozy.MiddleComparison Sarkozy.MiddleRefinement Sarkozy.ComparisonLawPaper Sarkozy.SignedEstimates ChosenMiddle
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityMoments Sarkozy.DensityUpgrade Sarkozy.DensityChain
open Classical
set_option synthInstance.maxSize 1024
set_option maxRecDepth 16384
set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000

private theorem frame_excess {b : Blk} (w : Target.Weil) (i : Fin 33) (hs : blockSite b=.inl i)
    (hne : MiddleNonempty (primes b)) (ρ : FiniteLaw (ZMod 6 × Fin 2 → PartV.BlockLabel (primes b)))
    (W : MiddleWeights) (I : MiddleInputs) {r : ℝ} (hr : 0 ≤ r)
    (hw : W=pieceWeights i) (hI : I=pieceInputs i) (hrb : r=1/√(blockLeast b:ℝ)) (e : ChangeType) :
    let D := middleFrame (primes b) hne ρ W I hr (firstInputs.bmin b) (classThree_blockPrimes b)
    let κ := prices i
    let R := (ofFoldM (primes b) (classThree_blockPrimes b) hne ρ W I hr (firstInputs.bmin b)
      (physicalFolds w b) MainFinal2.tPaper MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
      (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE).toReplacements
    let Z := (matchingResources b i hne).1 •
      ((∑j,env (jointFrame b i hne).F (true,⟨.D,foldPat j⟩))+∑j,env (jointFrame b i hne).F (true,⟨.S,j⟩))
    let K := (∑t,R.piT t e • envT D t)-(if e=.skew then Z else 0)
    IsPositiveRecord K ∧ RecordMoment K params.densityExponent := by
  subst W I r
  intro D κ R Z K
  have f := MiddleExcess.physical_measure_facts i hs hne ρ (physicalFolds w b) e
  exact ⟨f.1,f.2.1⟩

private theorem spec_excess {b : Blk} (w : Target.Weil) (i : Fin 33) (hs : blockSite b=.inl i)
    (S : PaperBlockSpec blockMap b) (sh : ShapeAt i S) (hu : specUpper S=false) (e : ChangeType) :
    let hn := blockNonempty w b
    let κ := prices i
    let D := jointFrame b i hn
    let SD := FoldSpec.toSpecDataM w firstInputs MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
      (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE S (selectedMiddleFolds w S hu)
    let A := atomOf w firstInputs S SD
    let Z := (matchingResources b i hn).1 • ((∑j,env D.F (true,⟨.D,foldPat j⟩))+∑j,env D.F (true,⟨.S,j⟩))
    let K := (∑t,A.πt t e • A.D t e)-(if e=.skew then Z else 0)
    IsPositiveRecord K ∧ RecordMoment K params.densityExponent := by
  cases S with
  | upper _ => contradiction
  | middleUniform M | middleIndividual M | middleCoherent M =>
    obtain ⟨hw,hI,hr⟩ := sh
    intro hn κ D SD A Z K
    exact frame_excess w i hs M.hne _ M.W M.I M.hr hw hI (hr.trans (MainFinal.blockScale_eq_inv_sqrt b)) e

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

local notation "I₀" => U.toPrefix (hMR:=hMR) (hFour:=hFour) prices

/-- The law in every genuine excess-piece orientation has a unit moment
on every middle atom, including the case where positive skew mass remains
on the two fold diagonals after the four native tags are paid. -/
theorem middle_excess_data (L : ℕ) (a : ScaleAtom L) (h : a∈middleSites L) (e : ChangeType) :
    IsPositiveRecord (fullPacket H L a e-rawChange H L a e) ∧
      RecordMoment (fullPacket H L a e-rawChange H L a e) params.densityExponent := by
  obtain ⟨b,i,rfl,hs⟩ := middleSite_has_block a h
  let D := jointFrame b i (blockNonempty hW b)
  let Z := (matchingResources b i (blockNonempty hW b)).1 •
    ((∑j,env D.F (true,⟨.D,foldPat j⟩))+∑j,env D.F (true,⟨.S,j⟩))
  let test := fun K : SlotMeasure (PartV.BlockLabel (primes b)) => IsPositiveRecord K ∧ RecordMoment K params.densityExponent
  have pre : let a := (I₀).toFamily.pre (.inr b)
      test ((∑t,a.πt t e • a.D t e)-(if e=.skew then Z else 0)) := by
    dsimp only
    rw [U.pre_middle prices b i hs]
    exact spec_excess hW i hs (spec A hW b) (selected_shape A hW b i hs) (middleSite_notUpper b i hs) e
  rw [rawChange,ite_eq_left h]
  have arms : fourArms hW L (blockEmbedding L b)=Z := by
    change fourArms hW L (.inl (.inr b))=_
    simp only [fourArms,meanMatchingResources,meanNativeDiagonal,hs,Bool.false_eq_true,ite_false,ite_true]
    rfl
  rw [arms]
  exact pre

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
