module

public import Supplement.PhysicalSelectedFiniteUpperRawSlots

/-! Raw finite-upper and middle-skew packets. The subtraction of the raw
submeasure is performed on each individual changed site. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.BlockFrame Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.MainTarget
  Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion
  Sarkozy.RecordInduction.Production Sarkozy.Variance Sarkozy.FirstStagePaper Sarkozy.MiddleRefinement
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.TheoremCBlock ChosenMiddle
open Classical
set_option maxHeartbeats 900000
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1024
open Sarkozy.BracketEnergy Sarkozy.RecordExpansion.Choice

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
local notation "AtomLaw" => TheoremCBlock.AtomMeasure paperM0 (paperAtomMap blockMap) paperTail
local notation "Fₗ" => blockLift paperM0 (paperAtomMap blockMap) paperTail

/-- The same raw skew weight is used at both folded orientations and both
matching orientations. -/
noncomputable def fourArms (w : Target.Weil) (L : ℕ) (a : ScaleAtom L) : AtomLaw L a :=
  (meanMatchingResources w L a).1 •
    ((∑j,meanNativeDiagonal w L true j a)+(∑j,meanNativeDiagonal w L false j a))

theorem fourArms_positive (w : Target.Weil) (L : ℕ) (a : ScaleAtom L) :
    reservedCut.Positive (fourArms w L a) :=
  ((ReflectionCut.Positive.sum univ (fun j _ => meanNativeDiagonal_positive w L true j a)).add
    (ReflectionCut.Positive.sum univ (fun j _ => meanNativeDiagonal_positive w L false j a))).smul
      (meanResources_order w L a).1

variable (H : ComplementBounds (prefixOnly G) d)
local notation "D" => productionData H

/-- Off the designated blocks the entire change is charged to the remaining
comparison envelope. At an upper site the full physical packet is retained. -/
noncomputable def rawChange (L : ℕ) (a : ScaleAtom L) (e : ChangeType) : AtomLaw L a :=
  if a∈middleSites L then if e=.skew then fourArms hW L a else 0
  else if a∈sites L then fullPacket H L a e else 0

noncomputable def rawEntry (L : ℕ) (bg : ∀a,AtomLaw L a) (a : ScaleAtom L) :
    Option ChangeType → AtomLaw L a
  | none => bg a
  | some e => rawChange H L a e

theorem rawChange_positive (L : ℕ) (a : ScaleAtom L) (e : ChangeType) :
    reservedCut.Positive (rawChange H L a e) := by
  unfold rawChange
  split_ifs <;> first | exact fourArms_positive hW L a | exact fullPacket_positive H L a e | exact Variance.positive_zero _

theorem rawEntry_positive (L : ℕ) (bg : ∀a,AtomLaw L a) (hb : ∀a,reservedCut.Positive (bg a))
    (a : ScaleAtom L) (e : Option ChangeType) : reservedCut.Positive (rawEntry H L bg a e) := by
  cases e with
  | none => exact hb a
  | some e => exact rawChange_positive H L a e

noncomputable def rawPackedEnergy (L : ℕ) (B : Finset ℤ) (bg : ∀ a,AtomLaw L a)
    (κ : ScaleAtom L → Option ChangeType) :=
  diagonalIntegral (tensorLaw (fun a => rawEntry H L bg a (κ a))) (Fₗ L B)

noncomputable def rawCost (L : ℕ) (B : Finset ℤ) (bg : ∀a,AtomLaw L a) :=
  ∑κ∈touchingEven (sites L),rawPackedEnergy H L B bg κ

/-- A marked square-clique or tail site, or a symmetric middle change, is
excluded from the raw family. Its full weight remains in the completion. -/
noncomputable def allowedRaw (L : ℕ) (κ : ScaleAtom L → Option ChangeType) : Prop :=
  ∀a e,κ a=some e → a∈sites L ∨ (a∈middleSites L ∧ e=.skew)

theorem raw_zero_off (L : ℕ) (B : Finset ℤ) (bg : ∀a,AtomLaw L a)
    (κ : ScaleAtom L → Option ChangeType) (off : ¬allowedRaw L κ) : rawPackedEnergy H L B bg κ=0 := by
  unfold allowedRaw at off
  push Not at off
  obtain ⟨a,e,he,hu,hm⟩ := off
  have hz : rawEntry H L bg a (κ a)=0 := by
    rw [he,rawEntry,rawChange]
    by_cases h : a∈middleSites L
    · rw [ite_eq_left h,ite_eq_right (hm h)]
    · rw [ite_eq_right h,ite_eq_right hu]
  unfold rawPackedEnergy
  rw [tensorLaw_eq_zero_of_factor _ a hz]
  rfl

private theorem sum_on_nonzero {Y : Type} (S : Finset Y) (pred : Y → Prop) (z : Y → ℝ)
    (vanish : ∀y,¬pred y → z y=0) : (∑y∈S,z y)=∑y∈S.filter pred,z y := by
  symm
  apply sum_subset (filter_subset ..)
  intro y hy no
  exact vanish y (fun h => no (mem_filter.mpr ⟨hy,h⟩))

attribute [local irreducible] sites middleSites touchingEven allowedRaw rawPackedEnergy

theorem rawCost_finite (L : ℕ) (B : Finset ℤ) (bg : ∀a,AtomLaw L a) :
    rawCost H L B bg=∑κ∈(touchingEven (sites L)).filter (allowedRaw L),rawPackedEnergy H L B bg κ :=
  sum_on_nonzero _ (allowedRaw L) (rawPackedEnergy H L B bg) (raw_zero_off H L B bg)

section Shapes
variable (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d' : LedgerInputs.Channel → ℝ}
  (Z : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d')

theorem rawSlot_sum (left : Bool) (L : ℕ) (a : ScaleAtom L) (e : Option ChangeType) :
    (∑c,rawSlot U g Z left L a e c)=rawEntry Z L ((productionData Z).GB.N₀ L) a e := by
  have four {W : Type} [AddCommMonoid W] (v : MeanSupport.Coarse → W) :
      (∑c,v c)=v .inactive+v .generic+v .matching+v .fold := by
    have hu : (univ : Finset MeanSupport.Coarse)={.inactive,.generic,.matching,.fold} := by decide
    simp [hu,add_assoc]
  by_cases hm : a∈middleSites L
  · cases e with
    | none => exact unchanged_middle U g Z left L a hm
    | some e =>
      rw [four]
      cases e with
      | sym => simp [rawSlot,rawEntry,rawChange,middleSlotRate,hm]
      | skew =>
        simp only [rawSlot,rawEntry,rawChange,middleSlotRate,hm,fourArms,meanOrientedRecord,ite_true,zero_smul,smul_add,zero_add]
        exact add_comm _ _
  · rw [four]
    cases e with
    | none => simp [rawSlot,rawEntry,hm,outside_reference Z L a hm]
    | some e => simp [rawSlot,rawEntry,rawChange,hm]

theorem rawCost_shapes (left : Bool) (L : ℕ) (B : Finset ℤ) :
    rawCost Z L B ((productionData Z).GB.N₀ L)=
      ∑κ∈touchingEven (sites L),∑σ : ScaleAtom L → MeanSupport.Coarse,
        diagonalIntegral (tensorLaw (fun a => rawSlot U g Z left L a (κ a) (σ a))) (Fₗ L B) := by
  unfold rawCost
  apply sum_congr rfl
  intro κ _
  unfold rawPackedEnergy
  rw [←funext (fun a => rawSlot_sum U g Z left L a (κ a)),tensorLaw_sum,diagonalIntegral_sum]
end Shapes

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
