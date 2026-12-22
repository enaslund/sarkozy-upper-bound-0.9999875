module

public import Supplement.PhysicalSelectedJointMeanSupport
public import Supplement.PhysicalSelectedJointPairs
public import Supplement.PhysicalSelectedJointRootProducts
public import Sarkozy.Variance.RestorationBlocks

/-! The polarized family of the joint mean on its actual multisite supports.
Two chosen E-add/G factors restore the two comparison fold diagonals at the
coefficient 2α/H* in each factor. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.MiddleRefinement
  Sarkozy.BracketEnergy Sarkozy.FiveType Sarkozy.EnvelopeSteps ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

namespace MeanSupport

private theorem family_alpha_iff {J : Type} [Fintype J] [DecidableEq J] (f : J → Bool) (τ : J → MeanLetter) :
    family f τ=.alpha ↔ polarized f τ := by
  classical
  by_cases h : polarized f τ
  · simp [family,h]
  · simp only [family,h,ite_false,iff_false]
    split_ifs <;> decide

/-- The full polarization family on one mask reduces to the tensor product
of E-add plus G at precisely the active sites. -/
theorem alpha_eq {J : Type} [Fintype J] [DecidableEq J] {X : J → Type} [∀ a,Fintype (X a)] [∀ a,DecidableEq (X a)]
    (μ : ∀ a,SlotMeasure (X a)) (p : ∀ a,MeanLetter → SlotMeasure (X a)) (f : J → Bool) (F : (∀ a,X a) → ℝ) :
    amount μ p f F .alpha=supportEnergy μ (fun a => p a .eadd+p a .gpol) F f := by
  classical
  let q (a : J) (t : MeanLetter) := if t=.eadd ∨ t=.gpol then p a t else 0
  have he := total μ (fun a => p a .eadd+p a .gpol) q (fun a => by simp [sum_meanLetter,q]) f F
  rw [←he,amount,sum_filter]
  apply sum_congr rfl
  intro τ _
  by_cases h : polarized f τ
  · rw [ite_eq_left ((family_alpha_iff f τ).mpr h)]
    apply congrArg (fun M => diagonalIntegral (tensorLaw M) F)
    funext a
    cases hf : f a with
    | true => simp only [letterAt,hf,ite_true,q,h a hf]
    | false => simp only [letterAt,hf,Bool.false_eq_true,ite_false]
  · rw [ite_eq_right (fun e => h ((family_alpha_iff f τ).mp e))]
    unfold polarized at h
    push Not at h
    obtain ⟨a,hf,hn⟩ := h
    have hz : letterAt μ q f a (τ a)=0 := by
      simp only [letterAt,hf,ite_true,q]
      exact ite_eq_right (fun hp => hp.elim hn.1 hn.2)
    unfold value
    rw [tensorLaw_eq_zero_of_factor _ a hz]
    rfl

end MeanSupport

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail

/-- Local normalized fold before and after domination by its two true
comparison fold diagonals. Values away from the middle are unused. -/
noncomputable def meanPolarRecord (w : Target.Weil) (restored : Bool) (L : ℕ) :
    (a : ScaleAtom L) → TheoremCBlock.AtomMeasure paperM0 blocks paperTail L a
  | .inl (.inr b) => match blockSite b with
    | .inl i => let D := jointFrame b i (blockNonempty w b)
                if restored then restoredFold b i (blockNonempty w b) else D.P⁻¹ • D.Ffold
    | .inr _ => 0
  | .inl (.inl _) | .inr _ => 0

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

/-- The outside changes retained at positions of the first family. -/
noncomputable def meanPolarOutside (left : Bool) (L : ℕ) (f : ScaleAtom L → Bool) (a : ScaleAtom L) :=
  if f a then selectedMeanLetter U g H false left L a .eadd+selectedMeanLetter U g H false left L a .gpol
  else (productionData H).R.law paperTail L a

noncomputable def activeMask {J : Type} [Fintype J] (f : J → Bool) := univ.filter fun a => f a=true

private theorem polarized_site (left : Bool) (L : ℕ) (f : ScaleAtom L → Bool) {a : ScaleAtom L}
    (ha : a∈activeMask f) (hm : MiddleSupport (activeMask f)) :
    let E := meanPolarOutside U g H left L f a
    let F := meanPolarRecord hW false L a
    let R := meanPolarRecord hW true L a
    ((firstChamberCut 0).Positive (E+F) ∧ (firstChamberCut 0).Positive (E-F)) ∧
      reservedCut.Positive R ∧ reservedCut.Below R F := by
  obtain ⟨b,i,rfl,hs⟩ := hm a ha
  have hf := (mem_filter.mp ha).2
  let hn := blockNonempty hW b
  simp only [meanPolarOutside,selectedMeanLetter,meanPolarRecord,hf,hs,Bool.false_eq_true,ite_true,ite_false,
    actualMeanLetter,←smul_add]
  exact ⟨by simpa only [←smul_add] using jointFoldPolarSite A hs hn,jointFoldRestore hs hn⟩

noncomputable def restoredPairValue (left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool) (T : Finset (ScaleAtom L)) :=
  diagonalIntegral (tensorLaw (onBlocks T (meanPolarRecord hW true L) (meanPolarOutside U g H left L f))) (Fₗ L B)

private theorem energy_order {X : Type} (c : ReflectionCut Slot) {M N : ((Slot → X) → ℝ) →ₗ[ℝ] ℝ} (h : c.Below M N)
    (F : X → ℝ) : diagonalIntegral M F≤diagonalIntegral N F := by
  have he := h.diagonal_nonneg F
  change 0≤(N-M) _ at he
  exact sub_nonneg.mp he

/-- At every pair of actual middle sites the product of both restored fold
records is paid by the polarized mean word, with reference on its complement. -/
theorem restoredPairValue_le (left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool)
    (hm : MiddleSupport (activeMask f)) (T : Finset (ScaleAtom L)) (hT : T⊆activeMask f) :
    restoredPairValue U g H left L B f T≤allocatedMeanFamily U g H left L B f .alpha := by
  let E := meanPolarOutside U g H left L f
  let F := meanPolarRecord hW false L
  let R := meanPolarRecord hW true L
  let C := firstChamberCut 0
  have src (a) (ha : a∈activeMask f) := polarized_site U g H left L f ha hm
  have un (a) (ha : a∉activeMask f) : E a=(productionData H).R.law paperTail L a := by
    have hh : f a≠true := fun hh => ha (mem_filter.mpr ⟨mem_univ _,hh⟩)
    exact ite_eq_right hh
  have θpos (a) : C.Positive (E a) := by
    by_cases h : a∈activeMask f
    · exact (ReflectionCut.bracket_of_add_sub_positive (src a h).1.1 (src a h).1.2).left_positive
    · rw [un a h];exact (productionData H).law_positive (Or.inl ⟨0,rfl⟩) L a
  have ιpos (a) : reservedCut.Positive (E a) := by
    by_cases h : a∈activeMask f
    · change reservedCut.Positive (ite _ _ _)
      rw [ite_eq_left (mem_filter.mp h).2]
      exact (selectedMeanLetter_pos U g H false left L a .eadd).add (selectedMeanLetter_pos U g H false left L a .gpol)
    · rw [un a h];exact (productionData H).law_positive (Or.inr (Or.inr rfl)) L a
  have h₁ : reservedCut.Below (tensorLaw (onBlocks T R E)) (tensorLaw (onBlocks T F E)) := by
    apply below_tensorLaw
    · intro a; unfold onBlocks; split_ifs with ha
      · exact (src a (hT ha)).2.1
      · exact ιpos a
    · intro a; unfold onBlocks; split_ifs with ha
      · exact (src a (hT ha)).2.2
      · exact below_refl _ _
  have h₂ : C.Below (tensorLaw (onBlocks T F E)) (tensorLaw E) := by
    apply (add_sub_positive_tensorLaw (A:=E) (Bm:=onBlocks T F E) ?_ ?_).2
    · intro a; unfold onBlocks; split_ifs with ha
      · exact (src a (hT ha)).1.1
      · exact (θpos a).add (θpos a)
    · intro a; unfold onBlocks; split_ifs with ha
      · exact (src a (hT ha)).1.2
      · rw [sub_self];exact Variance.positive_zero _
  have last : allocatedMeanFamily U g H left L B f .alpha=diagonalIntegral (tensorLaw E) (Fₗ L B) := by
    change MeanSupport.amount _ (selectedMeanLetter U g H true left L) _ _ .alpha=_
    rw [MeanSupport.alpha_eq]
    unfold supportEnergy
    apply congrArg (fun M => diagonalIntegral (tensorLaw M) (Fₗ L B))
    funext a
    change (if f a then _ else _)=if f a then _ else _
    by_cases hf : f a=true
    · rw [ite_eq_left hf,ite_eq_left hf]
      rcases a with (q|b)|j
      · rfl
      · cases hs : blockSite b with
        | inr i => simp only [selectedMeanLetter,hs]
        | inl i => simp only [selectedMeanLetter,hs,ite_true,Bool.false_eq_true,ite_false,allocatedMeanLetter]
      · rfl
    · rw [ite_eq_right hf,ite_eq_right hf]
  rw [last]
  exact (energy_order reservedCut h₁ _).trans (energy_order C h₂ _)

/-- The coefficient of a marked pair is 1/binom(n,2), averaged over the
actual pairs of this mask. Other supports keep their original alpha family. -/
noncomputable def polarizedMeanPrice (left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool) := open Classical in
  let T := (activeMask f).powersetCard 2
  if MiddleSupport (activeMask f) ∧ T.Nonempty then
    (∑ e∈T,restoredPairValue U g H left L B f e)/(T.card:ℝ)
  else allocatedMeanFamily U g H left L B f .alpha

theorem polarizedMeanPrice_le (left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool) :
    polarizedMeanPrice U g H left L B f≤allocatedMeanFamily U g H left L B f .alpha := by
  classical
  dsimp only [polarizedMeanPrice]
  split_ifs with h
  · apply (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr h.2))).mpr
    have hh := sum_le_sum fun T (ht : T∈(activeMask f).powersetCard 2) =>
      restoredPairValue_le U g H left L B f h.1 T (mem_powersetCard.mp ht).1
    rwa [sum_const,nsmul_eq_mul,mul_comm] at hh
  · rfl

end Sarkozy.RecordInduction.Selected.Repair
