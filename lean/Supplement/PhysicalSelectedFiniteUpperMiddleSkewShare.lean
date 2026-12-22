module

public import Supplement.PhysicalSelectedFiniteUpperMiddleRawFraction
public import Supplement.PhysicalSelectedFiniteUpperExcessPrice
public import Supplement.PhysicalSelectedLeadingStar
import all Supplement.PhysicalSelectedFiniteUpperRawMoments

/-! On each actual middle site the four physical raw diagonals cover seven
eighths of its total skew comparison mass. The same inequality holds after
the site selection price is applied. -/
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

private theorem middleSpec_skew_share {b : Blk} (w : Target.Weil) (i : Fin 33) (hs : blockSite b=.inl i)
    (S : PaperBlockSpec blockMap b) (sh : ShapeAt i S) (hu : specUpper S=false) :
    let hn := blockNonempty w b
    let κ := prices i
    let SD := FoldSpec.toSpecDataM w firstInputs MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
      (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE S (selectedMiddleFolds w S hu)
    let A := atomOf w firstInputs S SD
    foldAtData w κ S SD → (∑t,A.πt t .skew) ≤ 32/7*(matchingResources b i hn).1 := by
  cases S with
  | upper _ => contradiction
  | middleUniform M | middleIndividual M | middleCoherent M =>
    obtain ⟨hw,hI,hr⟩ := sh
    intro hn κ sd A hfold
    exact MiddleExcess.frame_skew_cap i hs M.hne _ M.W M.I M.hr hw hI
      (hr.trans (MainFinal.blockScale_eq_inv_sqrt b)) (physicalFolds w b) hfold

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

local notation "I₀" => U.toPrefix (hMR:=hMR) (hFour:=hFour) prices

theorem middle_skew_share (L : ℕ) (a : ScaleAtom L) (mid : a∈middleSites L) :
    7*fullChangePrice U g H L a .skew ≤ 8*rawChangePrice U g H L a .skew := by
  have hfold := comparisonFolds hW A
  obtain ⟨b,i,ha,hs⟩ := middleSite_has_block a mid
  subst a
  let a := blockEmbedding L b
  let m := (matchingResources b i (blockNonempty hW b)).1
  have pre : let site := (I₀).toFamily.pre (.inr b)
             (∑t,site.πt t .skew)≤32/7*m := by
    dsimp only
    rw [U.pre_middle prices b i hs]
    exact middleSpec_skew_share hW i hs (spec A hW b) (selected_shape A hW b i hs) (middleSite_notUpper b i hs) (hfold b i hs)
  have full : mass (fullPacket H L a .skew)≤32/7*m := (full_mass U g H L a .skew).le.trans pre
  have raw : mass (rawChange H L a .skew)=4*m := by
    rw [rawChange,ite_eq_left mid,ite_eq_left rfl,(fourArms_data hW L a mid).2.2]
    change 4*(meanMatchingResources hW L (.inl (.inr b))).1=4*m
    simp only [meanMatchingResources,hs]
    rfl
  have physical : 7*mass (fullPacket H L a .skew) ≤ 8*mass (rawChange H L a .skew) := by
    rw [raw]
    linarith only [full]
  unfold fullChangePrice rawChangePrice
  rw [←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right physical (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
