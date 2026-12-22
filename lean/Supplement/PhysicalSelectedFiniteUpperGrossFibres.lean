module

public import Supplement.PhysicalSelectedFiniteUpperGrossRates

/-! The diagonal at a specified filled upper word and middle pattern is the
one in the paper's mean subtraction. The four oriented tags are retained
throughout the identification. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.BlockFrame Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.MainTarget
  Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion
  Sarkozy.RecordInduction.Production Sarkozy.Variance Sarkozy.FirstStagePaper Sarkozy.MiddleRefinement
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.TheoremCBlock ChosenMiddle
attribute [local irreducible] sites middleSites markedSites meanMatchingResources meanNativeDiagonal selectedMeanLetter rawMeanSite
attribute [local irreducible] packetRecord meanOrientedRecord insertMiddle markedRate rawSlot

open Classical
set_option maxHeartbeats 100000
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false
open Sarkozy.BracketEnergy Sarkozy.RecordExpansion.Choice

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

local notation "D" => productionData H
local notation "AtomLaw" => TheoremCBlock.AtomMeasure paperM0 (paperAtomMap blockMap) paperTail
local notation "Fₗ" => blockLift paperM0 (paperAtomMap blockMap) paperTail

noncomputable def localPacketDiagonal (left : Bool) (L : ℕ) (u : ScaleAtom L → Option ChangeType)
    (σ : ScaleAtom L → MeanSupport.Coarse) (a : ScaleAtom L) (j : Fin 2) : AtomLaw L a :=
  if σ a=.inactive ∨ σ a=.generic then
    if j=0 then packetRecord U g H left L u σ (fun _ => j) a else 0
  else packetRecord U g H left L u σ (fun _ => j) a

private theorem no_upper {J : Type} [Fintype J] {s : Finset J} {u : J → Option ChangeType}
    (hu : markedSites u ⊆ s) (a : J) (ha : a∉s) : u a=none := by
  cases h : u a with
  | none => rfl
  | some e => exact False.elim (ha (hu (by simp only [markedSites,mem_filter,mem_univ,true_and,h,Option.isSome_some])))

private theorem inserted_slot (left : Bool) (L : ℕ) (u : ScaleAtom L → Option ChangeType) (hu : markedSites u⊆sites L)
    (σ : ScaleAtom L → MeanSupport.Coarse) (hm : supportedInside σ (middleSites L))
    (T : Finset (ScaleAtom L)) (ht : T⊆matchingMask σ) (a : ScaleAtom L) :
    rawSlot U g H left L a (insertMiddle u σ T a) (σ a)=
      markedRate hW σ T a • ∑j,localPacketDiagonal U g H left L u σ a j := by
  have mark : a∈T → σ a=.matching := fun h => (mem_filter.mp (ht h)).2
  by_cases mid : a∈middleSites L
  · have off := no_upper hu a (mem_sdiff.mp (show a∈blockSites L \ sites L by simpa only [middleSites] using mid)).2
    have ungate (j : Fin 2) : localPacketDiagonal U g H left L u σ a j=meanOrientedRecord U g H left L a (σ a) j := by
      cases h : σ a <;> by_cases hj : j=0 <;> simp only [localPacketDiagonal,h,hj,packetRecord,off,meanOrientedRecord,ite_true,ite_false,reduceCtorEq,or_false,or_true,or_self,one_smul]
    simp_rw [ungate]
    unfold rawSlot
    rw [ite_eq_left mid]
    apply congrArg (· • ∑ j,meanOrientedRecord U g H left L a (σ a) j)
    cases h : σ a <;> by_cases hT : a∈T
    all_goals first | exact False.elim (MeanSupport.Coarse.noConfusion (h.symm.trans (mark hT)))
                    | simp only [insertMiddle,foldMask,mem_union,mem_filter,mem_univ,true_and,h,hT,off,middleSlotRate,markedRate,rawMeanSite,ite_true,ite_false,reduceCtorEq,or_true,or_false,true_or,false_or,one_mul,mul_one]
  · have hi : σ a=.inactive := by_contra fun h => mid (hm a h)
    have no : a∉T := fun h => MeanSupport.Coarse.noConfusion (hi.symm.trans (mark h))
    have same : insertMiddle u σ T a = u a := by simp only [insertMiddle,foldMask,mem_union,mem_filter,mem_univ,true_and,hi,no,reduceCtorEq,or_false,ite_false]
    rw [same]
    cases he : u a with
    | none => simp [rawSlot,mid,hi,he,markedRate,no,rawMeanSite,localPacketDiagonal,packetRecord,meanOrientedRecord]
    | some e =>
      have ha : a∈sites L := hu (by simp only [markedSites,mem_filter,mem_univ,true_and,he,Option.isSome_some])
      simp [rawSlot,mid,hi,he,ha,markedRate,no,rawMeanSite,localPacketDiagonal,packetRecord,fullPacket_upper H L a ha]

noncomputable def rawShapeEnergy (left : Bool) (L : ℕ) (B : Finset ℤ) (κ : ScaleAtom L → Option ChangeType)
    (σ : ScaleAtom L → MeanSupport.Coarse) :=
  diagonalIntegral (tensorLaw (fun a => rawSlot U g H left L a (κ a) (σ a))) (Fₗ L B)

theorem rawShapeEnergy_nonneg (left : Bool) (L : ℕ) (B : Finset ℤ) (κ : ScaleAtom L → Option ChangeType)
    (σ : ScaleAtom L → MeanSupport.Coarse) : 0 ≤ rawShapeEnergy U g H left L B κ σ :=
  energy_nonneg_of_positive reservedCut (fun a => rawSlot_positive U g H left L a (κ a) (σ a)) _

set_option maxHeartbeats 650000 in
theorem inserted_shape_energy (left : Bool) (L : ℕ) (B : Finset ℤ)
    (u : ScaleAtom L → Option ChangeType) (hu : markedSites u⊆sites L)
    (σ : ScaleAtom L → MeanSupport.Coarse) (hm : supportedInside σ (middleSites L))
    (T : Finset (ScaleAtom L)) (ht : T⊆matchingMask σ) :
    rawShapeEnergy U g H left L B (insertMiddle u σ T) σ =
      (∏a,markedRate hW σ T a) * ∑j∈univ.filter (MeanOrientationFits σ),packetEnergy U g H left L B u σ j := by
  rw [rawShapeEnergy,oriented_energy_sum_factors _ (markedRate hW σ T)
    (localPacketDiagonal U g H left L u σ) _ (inserted_slot U g H left L u hu σ hm T ht)]
  apply congrArg ((∏a,markedRate hW σ T a)*·)
  rw [sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases v : MeanOrientationFits σ j
  · rw [ite_eq_left v]
    apply congrArg (fun Q => diagonalIntegral (tensorLaw Q) (Fₗ L B))
    funext a
    unfold localPacketDiagonal
    by_cases h : σ a=.inactive ∨ σ a=.generic
    · rw [ite_eq_left h,ite_eq_left (v a h)];simp only [packetRecord]
    · rw [ite_eq_right h];simp only [packetRecord]
  · rw [ite_eq_right v]
    unfold MeanOrientationFits at v
    push Not at v
    obtain ⟨a,ha,hj⟩ := v
    rw [tensorLaw_eq_zero_of_factor _ a (show localPacketDiagonal U g H left L u σ a (j a)=0 by simp [localPacketDiagonal,ha,hj])]
    rfl

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
