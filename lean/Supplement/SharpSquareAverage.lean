module

public import Supplement.SharpFibreResidues

/-! Restricting a uniform CRT residue to the changed atoms gives exactly the
uniform law on the pair of sharp and spectator labels. -/

@[expose] public section

open Finset
open scoped Classical

namespace Sarkozy.RecordInduction.BlockClosing

open Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.DensityFibre Sarkozy.DensityMoments
  Sarkozy.DensityUpgrade Sarkozy.EnvelopeEnergiesPaper Sarkozy.EnvelopeInputsBlock
  Sarkozy.FirstStagePaper Sarkozy.GramBracketPaper Sarkozy.PartVLaws Sarkozy.FourierArithmetic

private theorem selectedAverage {J : Type} [Fintype J] [DecidableEq J]
    (X : J → Type) [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)] (S : Finset J)
    {Q : Type} [Fintype Q] (labels : (∀ j : S, X j) ≃ Q) (g : Q → ℝ) :
    (FiniteLaw.uniform (∀ j, X j)).expect (fun x => g (labels (fun j => x j.1))) = coupledMean g := by
  let := labels.symm.nonempty
  let e := Equiv.piEquivPiSubtypeProd (fun j => j ∈ S) X
  have hs := expect_uniform_equiv e (fun w => g (labels w.1))
  change (FiniteLaw.uniform (∀ j, X j)).expect (fun x => g (labels (fun j => x j.1))) = _ at hs
  rw [hs, ← FiniteLaw.uniform_product, FiniteLaw.expect_product]
  simp only [FiniteLaw.expect_const]
  exact (expect_uniform_equiv labels g).trans (FiniteLaw.expect_uniform g)

variable {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blockOf : PaperJ0 → Bk}
  {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle}
  {spec : ∀ b, PaperBlockSpec blockOf b} {In : FirstStageInputs blockOf}
  {Gi : GramInputs blockOf spec}

variable (F : PhysicalRecords hW hMR hFour spec In Gi)
local notation "D" => F.toData
local notation "m" => crtModuli paperM0 (paperAtomMap blockOf) paperTail

theorem sharpLabels_uniform_average (L : ℕ) (f : ∀ b, CPiece D L b)
    [Fintype (SharpLabels D L f × SpecLabels D L f)] (g : SharpLabels D L f × SpecLabels D L f → ℝ) :
    (FiniteLaw.uniform (ResidueSpace (m L))).expect (fun x => g (sharpResidueEquiv F L f
      (fun b => x b.1))) = coupledMean g :=
  selectedAverage (fun b => ZMod (m L b)) (termAtoms D L f) (sharpResidueEquiv F L f) g

end Sarkozy.RecordInduction.BlockClosing
