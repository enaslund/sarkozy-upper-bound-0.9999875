module

public import Supplement.PhysicalSelectedFiniteUpperPositiveCompletion
public import Supplement.PhysicalSelectedJointMeanDiagonalInputs

/-! Positive record and unit mixed-moment checks for the actual finite raw
comparison packets at the published density exponent. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.BlockFrame Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.MainTarget
  Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion
  Sarkozy.RecordInduction.Production Sarkozy.Variance Sarkozy.FirstStagePaper Sarkozy.MiddleRefinement
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.EnvelopeInputs Sarkozy.TheoremCBlock
  Sarkozy.BracketEnergy Sarkozy.Structured Sarkozy.DensityChain2 ChosenMiddle
open Sarkozy.MiddleComparison Sarkozy.DensityChain
open Classical

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

local notation "D" => productionData H
local notation "AtomLaw" => TheoremCBlock.AtomMeasure paperM0 (paperAtomMap blockMap) paperTail

private theorem arm_unit (w : Target.Weil) (L : ℕ) (a : ScaleAtom L) (ha : a∈middleSites L) (d : Bool) (j : Fin 2) :
    UnitInsertion (meanNativeDiagonal w L d j a) := by
  obtain ⟨b,i,rfl,hs⟩ := middleSite_has_block a ha
  change UnitInsertion (meanNativeDiagonal w L d j (.inl (.inr b)))
  rw [meanNativeDiagonal,hs]
  cases d with
  | false => exact physical_mean_diagonal_unit w b i .S j (by decide) (by decide)
  | true => exact physical_mean_diagonal_unit w b i .D (foldPat j) (by decide) (by decide)

theorem fourArms_data (w : Target.Weil) (L : ℕ) (a : ScaleAtom L) (ha : a∈middleSites L) :
    IsPositiveRecord (fourArms w L a) ∧ RecordMoment (fourArms w L a) params.densityExponent ∧
      mass (fourArms w L a)=4*(meanMatchingResources w L a).1 := by
  let m := (meanMatchingResources w L a).1
  let K := fun i : Bool × Fin 2 => meanNativeDiagonal w L i.1 i.2 a
  have eq : fourArms w L a=∑i : Bool × Fin 2,m • K i := by
    simp only [fourArms,Fintype.sum_prod_type,Fintype.sum_bool,K,smul_add,smul_sum,m]
  have hM : 0 ≤ m := (meanResources_order w L a).1
  have hK (i : Bool × Fin 2) : UnitInsertion (K i) := arm_unit w L a ha i.1 i.2
  rw [eq]
  have hp := isPositiveRecord_sum univ _ fun i _ => isPositiveRecord_smul (hK i).positive hM
  refine ⟨hp,recordMoment_of_variation _ hp.1 _ (mixedLp_comb (fun _ => m) (fun _ => hM) K
    (fun i => (hK i).positive.1) (fun i => (hK i).moment)),?_⟩
  change (∑ i : Bool × Fin 2,m • K i) (fun _ => 1)=_
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  have ev (i : Bool × Fin 2) : K i (fun _ => 1)=1 := (hK i).mass_one
  simp only [ev,mul_one,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
  norm_num [m]

private theorem full_mass (L : ℕ) (a : ScaleAtom L) (e : ChangeType) :
    mass (fullPacket H L a e)=∑ t,(D).CL.πt L a t e := by
  change (∑t,(D).CL.πt L a t e • (D).CL.D L a t e) (fun _ => 1)=_
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun t _ => by rw [show (D).CL.D L a t e (fun _ => 1)=1 from ((D).CL.D_prob L a t e).2,mul_one]

theorem rawChange_data (L : ℕ) (a : ScaleAtom L) (e : ChangeType) :
    IsPositiveRecord (rawChange H L a e) ∧ RecordMoment (rawChange H L a e) params.densityExponent := by
  have zero : IsPositiveRecord (0 : AtomLaw L a) ∧ RecordMoment (0 : AtomLaw L a) params.densityExponent :=
    ⟨Sarkozy.DensityChain.isPositiveRecord_zero,(fun h => (lt_irrefl 0 h).elim)⟩
  unfold rawChange
  split_ifs with hm ht hu
  · exact ⟨(fourArms_data hW L a hm).1,(fourArms_data hW L a hm).2.1⟩
  · exact zero
  · rw [fullPacket_upper H L a hu]
    obtain ⟨b,_,rfl⟩ := mem_map.mp (show a∈univ.map (upperAtom L) from hu)
    obtain ⟨hP,hM,_⟩ := diagonalPacket_facts H L b e
    exact ⟨hP,recordMoment_of_variation _ hP.1 _ hM⟩
  · exact zero

theorem rawChange_mass_cap (L : ℕ) (a : ScaleAtom L) (e : ChangeType) :
    mass (rawChange H L a e) ≤ LargeSums.incPrice (D) L a := by
  have h := (rawChange_below U g H L a e).form_le (fun _ => 1)
  rw [form_one_one,form_one_one,full_mass] at h
  let p := (D).CL.π L
  have hp t x : 0 ≤ p a t x := mul_nonneg ((D).CL.πt_nonneg L a t x) ((D).selectionFactor_nonneg L a)
  have hm : (∑t,(D).CL.πt L a t e) ≤ ∑t,p a t e := sum_le_sum fun t _ =>
    le_mul_of_one_le_right ((D).CL.πt_nonneg L a t e) ((D).one_le_selectionFactor (by norm_num [decay]) L a)
  have hs : 0 ≤ symTotal p a := sum_nonneg fun t _ => hp t .sym
  have ha : 0 ≤ skewTotal p a := sum_nonneg fun t _ => hp t .skew
  have hL := TheoremCBlock.Structured.envPriceL_nonneg (D) L a
  have hR := TheoremCBlock.Structured.envPriceR_nonneg (D) L a
  refine (h.trans hm).trans ?_
  unfold LargeSums.incPrice
  cases e with
  | sym => change symTotal p a ≤ _;linarith only [ha,hL,hR]
  | skew => change skewTotal p a ≤ _;linarith only [hs,hL,hR]

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
