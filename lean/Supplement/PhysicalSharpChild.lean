module

public import Supplement.SharpSquareStepModel

/-! The sharp first stage from the weighted mean error of replacing the
actual parent outside energy by its square-step model at the child cutoff. -/

@[expose] public section

open Filter Finset
open scoped Topology Classical

namespace Sarkozy.RecordInduction.BlockClosing

open Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.Comparison Sarkozy.DensityFibre
  Sarkozy.DensityUpgrade Sarkozy.EnvelopeEnergiesPaper Sarkozy.EnvelopeInputsBlock
  Sarkozy.FirstStagePaper Sarkozy.GramBracketPaper Sarkozy.PartVLaws Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice

variable {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blockOf : PaperJ0 → Bk}
  {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle}
  {spec : ∀ b, PaperBlockSpec blockOf b} {In : FirstStageInputs blockOf}
  {Gi : GramInputs blockOf spec}

variable (F : PhysicalRecords hW hMR hFour spec In Gi)
local notation "D" => F.toData

/-- Weighted mean error of comparison to the square-step model with its explicit child cutoff. -/
def PhysicalRecords.SharpSquareComparison : Prop :=
  ∃ η : ℕ → ℝ, (∀ L, 0 < η L) ∧ Tendsto η atTop (𝓝 0) ∧ ∃ c : ℝ, 0 ≤ c ∧
    Param.AtCounterexamples params F.toData.Y (fun L A =>
      ∀ σ : (∀ b, Option (F.toData.FS.Ib L b)), σ ≠ (fun _ => none) → ∀ j,
      1 ≤ countVec (F.toData.FS.tag L) σ j → ∀ f : (∀ b, CPiece D L b),
      (∀ b, cpieceCoef D L σ j b (f b) ≠ 0) →
      (∀ b, cpieceIsMu D L b (f b) = false → isSharpPiece D L b (f b) = false →
        0 < cpieceW D L b (f b)) →
      (∏ b, cpieceW D L b (f b)) * ((1 + 1/η L)^(params.densityExponent-1) *
          fibreModelError D L A f (sharpSquareEnergy F L A f (sharpChildCutoff F L f))) ≤
          (∏ b, cpieceM D L b (f b)) * remainder c L A)

theorem PhysicalRecords.sharpFibreModels_of_children (hn : Function.Surjective (paperAtomMap blockOf))
    (h : F.SharpSquareComparison) : F.SharpFibreModels := by
  obtain ⟨η,hη,hηt,c,hc,H⟩ := h
  refine ⟨η,sharpScaleError blockOf,hη,hηt,sharpScaleError_nonneg,sharpScaleError_tendsto,c,hc,?_⟩
  filter_upwards [H, eventually_ge_atTop 2] with L hL hL2
  intro C hC hind A hA hY σ hσ j hj f hf hs
  exact ⟨sharpSquareEnergy F L A f (sharpChildCutoff F L f),
    sharpSquareEnergy_le F hL2 hA hC hind hn hσ f hf (sharpChildRestored F L f),
    hL C hC hind A hA hY σ hσ j hj f hf hs⟩

end Sarkozy.RecordInduction.BlockClosing
