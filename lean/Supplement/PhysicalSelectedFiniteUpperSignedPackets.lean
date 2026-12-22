module

public import Supplement.PhysicalSelectedFiniteUpperOrientations
public import Supplement.PhysicalSelectedFiniteUpperSignedWords

/-! Full CP4 comparison packets, grouped at fixed global skew parity.
The signed first-stage background can be replaced in the packet expression
by isolating the atoms carrying the first-stage error. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice
  Sarkozy.RecordInduction.Production Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.BracketEnergy
  Sarkozy.Variance

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192

noncomputable def touchingEven {J : Type} [Fintype J] [DecidableEq J] (s : Finset J) :=
  open Classical in
  univ.filter (fun κ : J → Option ChangeType => ¬Disjoint (markedSites κ) s ∧ Even (skewSites κ).card)

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "AtomLaw" => TheoremCBlock.AtomMeasure paperM0 (paperAtomMap blockMap) paperTail
local notation "Fₗ" => blockLift paperM0 (paperAtomMap blockMap) paperTail

/-- The symmetric or skew packet on any atom, including middle and tail atoms. -/
noncomputable def fullPacket (L : ℕ) (a : ScaleAtom L) (e : ChangeType) : AtomLaw L a :=
  ∑ t,(D).CL.πt L a t e • (D).CL.D L a t e

theorem fullPacket_positive (L : ℕ) (a : ScaleAtom L) (e : ChangeType) :
    reservedCut.Positive (fullPacket H L a e) :=
  ReflectionCut.Positive.sum univ fun t _ => ((D).CL.bracket L a t e).left_positive

theorem fullPacket_upper (L : ℕ) (a : ScaleAtom L) (ha : a ∈ sites L) (e : ChangeType) :
    fullPacket H L a e=diagonalPacket H L a e := by
  simp only [fullPacket,diagonalPacket,letter,ite_eq_left ha]

noncomputable def comparisonPacket (L : ℕ) (bg : ∀ a,AtomLaw L a) (a : ScaleAtom L) :
    Option ChangeType → AtomLaw L a
  | none => bg a
  | some e => fullPacket H L a e

noncomputable def packedEnergy (L : ℕ) (B : Finset ℤ) (bg : ∀ a,AtomLaw L a)
    (κ : ScaleAtom L → Option ChangeType) :=
  diagonalIntegral (tensorLaw (fun a => comparisonPacket H L bg a (κ a))) (Fₗ L B)

noncomputable def completeCost (L : ℕ) (B : Finset ℤ) (bg : ∀ a,AtomLaw L a) :=
  ∑κ∈touchingEven (sites L),packedEnergy H L B bg κ

theorem completeCost_envelopes (L : ℕ) (B : Finset ℤ) (bg : ∀ a,AtomLaw L a) :
    completeCost H L B bg =
      ∑ω∈upperSelections H L,monomial ((D).CL.πt L) ω *
        diagonalIntegral (envelopeLaw bg ((D).CL.D L) ω) (Fₗ L B) := by
  classical
  let M (a : ScaleAtom L) := entryFactor (bg a) (fun t e => (D).CL.πt L a t e • (D).CL.D L a t e)
  have ctx (a : ScaleAtom L) (e : Option ChangeType) :
      comparisonPacket H L bg a e=groupSlot (M a) e := by cases e <;> rfl
  have local_sum (κ : ScaleAtom L → Option ChangeType) : packedEnergy H L B bg κ=
      ∑ω∈univ.filter (fun ω : Choice ((D).CL.T L) => orientation ω=κ),monomial ((D).CL.πt L) ω *
        diagonalIntegral (envelopeLaw bg ((D).CL.D L) ω) (Fₗ L B) := by
    unfold packedEnergy
    simp_rw [ctx]
    rw [orientation_tensor,diagonalIntegral_sum]
    apply sum_congr rfl
    intro ω _
    have he : tensorLaw (fun a => M a (ω a))=monomial ((D).CL.πt L) ω • envelopeLaw bg ((D).CL.D L) ω := by
      dsimp only [M]
      simp_rw [entryFactor_scaled]
      exact tensorLaw_smul _ _
    rw [he]
    rfl
  unfold completeCost
  simp_rw [local_sum]
  rw [sum_fiberwise_eq_sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext ω
  simp only [touchingEven,upperSelections,mem_filter,mem_univ,true_and,orientation_support,orientation_skews]

theorem signed_packet_cost (L : ℕ) (B : Finset ℤ) :
    -63*changedEnergy H .comparison L B ≤ 63*completeCost H L B ((D).GB.N L) := by
  rw [completeCost_envelopes]
  exact signed_selection_cost H L B

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
