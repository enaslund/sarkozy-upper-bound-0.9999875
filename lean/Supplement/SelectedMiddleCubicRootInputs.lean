module

public import Supplement.SelectedMiddleL20TiltCubicPhysical
public import Supplement.SelectedMiddleCoherentStarPairVerified

/-! Either the softened signed row or four specific errors on the unweighted
prime law are sufficient at each of the six selected tilted chamber pieces. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot
open Sarkozy.PartV Sarkozy.L20Cap
open Tilt.Resummed (piece)

structure CubicChamberCoherentLayerEstimates : Prop where
  individual : ∀ (j : Fin 6) (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart (piece j)≤p → p<pieceStop (piece j) →
    L20.Tilted.SelectedPrice.SoftLower j p ∨
      (∀ [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))], L20.Tilted.LinearChamber.PrimeErrors p)
  coherentLayer : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart 32≤p → p<pieceStop 32 → AtPrime 32 .layer p

theorem CubicChamberCoherentLayerEstimates.ofIndividualLower (h : IndividualLowerCoherentLayerEstimates) :
    CubicChamberCoherentLayerEstimates where
  individual j p _ h3 hp hs := Or.inl (h.individual j p h3 hp hs)
  coherentLayer := h.coherentLayer

theorem CubicChamberCoherentLayerEstimates.toIndividualLower (h : CubicChamberCoherentLayerEstimates)
    (w : Target.Weil) (ao : Target.AhlgrenOno) (four : Target.FourCycle) : IndividualLowerCoherentLayerEstimates where
  individual j p _ h3 hp hs := by
    rcases h.individual j p h3 hp hs with lower | errors
    · exact lower
    · exact L20.Tilted.LinearChamber.soft_of_prime_errors j hp h3 w ao four errors
  coherentLayer := h.coherentLayer

end Sarkozy.RecordInduction.MiddleRoot
