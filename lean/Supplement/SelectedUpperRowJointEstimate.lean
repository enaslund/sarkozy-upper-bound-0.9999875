module

public import Supplement.SelectedUpperRowLayerFoldVerified

@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.MiddleRange

open Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.BlockRows Sarkozy.UpperRecords
  Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs

/-- The coupled matching/fold quadratic lower bound, evaluated on the actual matching marginal. -/
def JointEstimate (p : ℕ) {X : Type} [Fintype X] [DecidableEq X]
    (E F : FiniteLaw (Fin 3 → X)) (v : Row) : Prop :=
  ∀ b, (nuOf E).weight b ≠ 0 → JointBlockLower (nubOf E b) (matchCov (kernelOf E E b))
    (foldCov (nubOf E b) (foldUnit E F b)) ((v.joint:ℝ)*(Real.sqrt p)⁻¹)

end Sarkozy.RecordInduction.UpperPrime.JointRows.MiddleRange
