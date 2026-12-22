module

public import Supplement.PhysicalSelectedFiniteUpperExcessCharges
public import Supplement.PhysicalSelectedFiniteUpperExcessCaps
public import Supplement.PhysicalSelectedFiniteUpperRawGramParityPrice
import all Supplement.PhysicalSelectedFiniteUpperRawGramParityPrice
import all Supplement.PhysicalSelectedFiniteUpperRawGramPrice
import all Supplement.PhysicalSelectedFiniteUpperPublishedPrice
import all Supplement.PhysicalSelectedFiniteUpperGramPrice
import all Supplement.PhysicalSelectedFiniteUpperRawMoments

public import Supplement.PhysicalSelectedFiniteUpperMiddleSkewShare
import all Supplement.PhysicalSelectedFiniteUpperExcessCharges
import all Supplement.PhysicalSelectedFiniteUpperExcessPrice

/-! The true skew excess is at most one eighth of the middle skew subtotal.
The entire clique and tail skews fit the separate published padding. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.MainTarget
  Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion
  Sarkozy.RecordInduction.Production Sarkozy.Variance Sarkozy.FirstStagePaper Sarkozy.MiddleRefinement
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.EnvelopeInputs Sarkozy.TheoremCBlock
  Sarkozy.BracketEnergy Sarkozy.Structured Sarkozy.DensityChain2 Sarkozy.FourierArithmetic ChosenMiddle
open Sarkozy.MiddleComparison Sarkozy.DensityChain Sarkozy.PaperFrame Sarkozy.RecordExpansion.Choice Sarkozy.IndexSupport
open Classical

set_option synthInstance.maxSize 1024
set_option maxRecDepth 16384
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1000000

local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

set_option linter.constructorNameAsVariable false

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A)
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) LedgerInputs.publishedChannels)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail


local notation "I₀" => U.toPrefix (hMR:=hMR) (hFour:=hFour) prices

theorem raw_price_le_full (L : ℕ) (a : ScaleAtom L) (e : ChangeType) :
    rawChangePrice U g H L a e≤fullChangePrice U g H L a e := by
  obtain ⟨full,raw⟩ := rates U g H L a e
  have excess : 0≤channelPrice U g H L a (e,true) := mul_nonneg
    (TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (signedChannel_data U g H L a (e,true)).1.1)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [←full,←raw]
  exact le_add_of_nonneg_left excess

private theorem point_skew (L : ℕ) (a : ScaleAtom L) :
    fullChangePrice U g H L a .skew ≤ skewTotal ((I₀).toFamily.comparison.π L) a := by
  have ha : 0≤decay := by norm_num [decay]
  have hs := hselF_of_parity (D) (prefix_pairwise (paper_pairwise L))
    (parity_blockPaperStandingAt _ decay ha recordIndex) (hsel_blockPaperStandingAt _ decay ha recordIndex) L a
  rw [fullChangePrice,full_mass U g H,sum_mul]
  exact sum_le_sum fun t _=>mul_le_mul_of_nonneg_left hs ((D).CL.πt_nonneg L a t .skew)

theorem signed_excess_caps (L : ℕ) :
    (∑a∈univ \ sites L,(fullChangePrice U g H L a .sym-rawChangePrice U g H L a .sym))≤0.000262727347 ∧
    (∑a∈univ \ sites L,(fullChangePrice U g H L a .skew-rawChangePrice U g H L a .skew))≤0.122797165493 := by
  let f := fun a=>fullChangePrice U g H L a .skew
  let r := fun a=>rawChangePrice U g H L a .skew
  let v := fun a=>f a-r a-f a/8
  obtain ⟨sym,skew⟩ := scalar_complement U g H L
  refine ⟨(sum_le_sum fun a _=>sub_le_self _ (scales_pos U g H L a .sym).2).trans sym,?_⟩
  have outer (a : ScaleAtom L) : v a ≤ skewTotal ((I₀).toFamily.comparison.π L) a := by
    obtain ⟨fp,rp⟩ := scales_pos U g H L a .skew
    exact (show v a≤f a by dsimp only [v,f,r];linarith only [fp,rp]).trans (point_skew U g H L a)
  have mid : middleSum L v≤0 := by
    unfold middleSum
    apply sum_nonpos
    intro b _
    split_ifs with other
    · have m : (.inl (.inr b):ScaleAtom L)∈middleSites L := by
        refine mem_sdiff.mpr ⟨?_,?_⟩
        · exact mem_map.mpr ⟨b,mem_univ _,rfl⟩
        · exact mem_compl.mp other
      have q := middle_skew_share U g H L _ m
      dsimp only [v,f,r]
      linarith only [q]
    · exact le_rfl
  have clique : (∑q : PrefixCoord,v (.inl (.inl q)))≤12/2^70 :=
    (sum_le_sum (s:=univ) fun q _=>outer (.inl (.inl q))).trans (clique_skew_total (I₀) L)
  have tail : (∑j : PaperJt L,v (.inr j))≤MainFinalF1c.tailAtTC :=
    (sum_le_sum (s:=univ) fun j _=>outer (.inr j)).trans ((I₀).toFamily.tailA L)
  have pad : (12:ℝ)/2^70+MainFinalF1c.tailAtTC≤1/10^12 := by
    norm_num [MainFinalF1c.tailAtTC,MainFinalF1c.kATC]
  have vcap : (∑a∈univ \ sites L,v a)≤1/10^12 := by
    have eq : univ \ sites L=otherAtoms L := by ext a;simp [otherAtoms,sites]
    rw [eq,sum_otherAtoms_eq,otherPrefixSum_eq]
    linarith only [clique,mid,tail,pad]
  change (∑a∈univ \ sites L,(f a-r a))≤_
  change (∑a∈univ \ sites L,(f a-r a-f a/8))≤_ at vcap
  rw [sum_sub_distrib,←sum_div] at vcap
  change (∑a∈univ \ sites L,f a)≤_ at skew
  linarith only [vcap,skew]

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
