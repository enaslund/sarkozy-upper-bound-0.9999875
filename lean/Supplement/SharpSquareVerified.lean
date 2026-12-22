module

public import Supplement.SharpSquareDC
public import Supplement.SharpSquareIntegrals
public import Supplement.SharpSquareRate

/-! The sharp first-stage comparison of the selected physical family. -/
@[expose] public section

open Filter
open scoped Topology

namespace Sarkozy.RecordInduction.BlockClosing

open Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.Comparison Sarkozy.DensityFibre
  Sarkozy.DensityUpgrade Sarkozy.EnvelopeEnergiesPaper Sarkozy.EnvelopeInputsBlock
  Sarkozy.FirstStagePaper Sarkozy.GramBracketPaper Sarkozy.PartVLaws

variable {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blockOf : PaperJ0 → Bk}
  {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle}
  {spec : ∀ b, PaperBlockSpec blockOf b} {In : FirstStageInputs blockOf}
  {Gi : GramInputs blockOf spec}

/-- The absolute error of replacing the actual outside energy by the
child's square-step energy satisfies the weighted comparison at the
published density exponent. -/
theorem PhysicalRecords.sharpSquareComparison (F : PhysicalRecords hW hMR hFour spec In Gi) :
    F.SharpSquareComparison := by
  obtain ⟨K,hK,h⟩ := sharpSquareDiagonalDC F
  apply F.sharpSquareComparison_of_rate (σ' := 1/250) (by norm_num [cancellationDecay]) hK
  filter_upwards [h] with L hL
  intro A _ f
  rw [← sharpSquareMean_eq F L A f]
  exact hL A f

end Sarkozy.RecordInduction.BlockClosing
