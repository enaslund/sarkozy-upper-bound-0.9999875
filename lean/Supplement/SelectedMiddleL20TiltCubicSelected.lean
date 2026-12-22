module

public import Supplement.SelectedMiddleL20TiltCubicPhysical
public import Supplement.SelectedMiddleCoherentStarPairVerified

/-! Prime-level inputs for the six individual tilts in the selected theorem. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot

open Sarkozy.L20Cap Sarkozy.PartV
open Tilt.Resummed (piece)

/-- The same four unweighted inequalities supply all six individual lower
chamber estimates. Each prime is required only on its selected interval. -/
theorem individualLowerCoherentLayer_of_prime_errors
    (w : Target.Weil) (ao : Target.AhlgrenOno) (four : Target.FourCycle)
    (errors : ∀ (j : Fin 6) (p : ℕ) [Fact p.Prime], p % 4 = 3 →
      pieceStart (piece j) ≤ p → p < pieceStop (piece j) →
      ∀ [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))], L20.Tilted.LinearChamber.PrimeErrors p)
    (layer : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 →
      pieceStart 32 ≤ p → p < pieceStop 32 → AtPrime 32 .layer p) :
    IndividualLowerCoherentLayerEstimates where
  individual j p _ h3 hp hstop :=
    L20.Tilted.LinearChamber.soft_of_prime_errors j hp h3 w ao four (errors j p h3 hp hstop)
  coherentLayer := layer

end Sarkozy.RecordInduction.MiddleRoot
