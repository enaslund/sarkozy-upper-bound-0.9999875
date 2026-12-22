module

public import Supplement.PhysicalSelectedFiniteUpperRawChanges
public import Supplement.PhysicalSelectedMiddleSkewArms

/-! Decompose the genuine positive CP4 envelope into its raw family and all
remaining positive changes. Each nonempty mask contains at least one local
remainder. The signed first-stage background stays in every unchanged slot. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.BlockFrame Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.MainTarget
  Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion
  Sarkozy.RecordInduction.Production Sarkozy.Variance Sarkozy.FirstStagePaper Sarkozy.MiddleRefinement
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.TheoremCBlock ChosenMiddle
open Classical
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
open Sarkozy.BracketEnergy Sarkozy.RecordExpansion.Choice

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

local notation "D" => productionData H
local notation "AtomLaw" => TheoremCBlock.AtomMeasure paperM0 (paperAtomMap blockMap) paperTail
local notation "Fₗ" => blockLift paperM0 (paperAtomMap blockMap) paperTail

theorem rawChange_below (L : ℕ) (a : ScaleAtom L) (e : ChangeType) :
    reservedCut.Below (rawChange H L a e) (fullPacket H L a e) := by
  by_cases hm : a∈middleSites L
  · rw [rawChange,ite_eq_left hm]
    cases e with
    | sym => simp only [reduceCtorEq,ite_false];exact (show reservedCut.Positive (fullPacket H L a .sym-0) by rw [sub_zero];exact fullPacket_positive H L a .sym)
    | skew =>
      rw [ite_eq_left rfl]
      obtain ⟨b,i,rfl,hs⟩ := middleSite_has_block a hm
      exact physical_middle_skew_arms U H L b i hs
  · rw [rawChange,ite_eq_right hm]
    split_ifs
    · exact below_refl _ _
    · change reservedCut.Positive (fullPacket H L a e-0)
      rw [sub_zero]
      exact fullPacket_positive H L a e

theorem rawEntry_below (L : ℕ) (bg : ∀a,AtomLaw L a) (a : ScaleAtom L) (e : Option ChangeType) :
    reservedCut.Below (rawEntry H L bg a e) (comparisonPacket H L bg a e) := by
  cases e with
  | none => exact below_refl _ _
  | some e => exact rawChange_below U g H L a e

noncomputable def excessPiece (L : ℕ) (B : Finset ℤ) (bg : ∀a,AtomLaw L a)
    (κ : ScaleAtom L → Option ChangeType) (m : ScaleAtom L → Bool) :=
  diagonalIntegral (tensorLaw (fun a =>
    if m a then comparisonPacket H L bg a (κ a)-rawEntry H L bg a (κ a)
    else rawEntry H L bg a (κ a))) (Fₗ L B)

noncomputable def excessCost (L : ℕ) (B : Finset ℤ) (bg : ∀a,AtomLaw L a) :=
  ∑κ∈touchingEven (sites L),∑m∈univ.erase (fun _ => false),excessPiece U g H L B bg κ m

theorem completeCost_split (L : ℕ) (B : Finset ℤ) (bg : ∀a,AtomLaw L a) :
    completeCost H L B bg=rawCost H L B bg+excessCost U g H L B bg := by
  unfold completeCost rawCost excessCost
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro κ _
  let R (a : ScaleAtom L) := rawEntry H L bg a (κ a)
  let E (a : ScaleAtom L) := comparisonPacket H L bg a (κ a)-R a
  have site (a) : comparisonPacket H L bg a (κ a)=R a+E a := by unfold E;abel
  have split : packedEnergy H L B bg κ=∑m,excessPiece U g H L B bg κ m := by
    unfold packedEnergy
    rw [funext site,tensorLaw_add_eq_sum,diagonalIntegral_sum]
    rfl
  have empty : excessPiece U g H L B bg κ (fun _ => false)=rawPackedEnergy H L B bg κ := by
    simp only [excessPiece,Bool.false_eq_true,ite_false,rawPackedEnergy]
  rw [split,←add_sum_erase _ _ (mem_univ (fun _ => false)),empty]

theorem excessCost_nonneg (L : ℕ) (B : Finset ℤ) (bg : ∀a,AtomLaw L a) (hbg : ∀a,reservedCut.Positive (bg a)) :
    0≤excessCost U g H L B bg := by
  apply sum_nonneg
  intro κ _
  apply sum_nonneg
  intro m _
  apply energy_nonneg_of_positive reservedCut
  intro a
  split_ifs <;> first | exact rawEntry_below U g H L bg a (κ a) | exact rawEntry_positive H L bg hbg a (κ a)

theorem signed_raw_and_excess (L : ℕ) (B : Finset ℤ) :
    -63*changedEnergy H .comparison L B ≤ 63*(rawCost H L B ((D).GB.N L)+excessCost U g H L B ((D).GB.N L)) := by
  rw [←completeCost_split U g H]
  exact signed_packet_cost H L B

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
