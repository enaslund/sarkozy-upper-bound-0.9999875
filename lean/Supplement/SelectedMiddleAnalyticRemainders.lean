module

public import Supplement.SelectedMiddleCoherentLayerVerified
public import Supplement.SelectedMiddleL20TiltCubicStarMixed
public import Supplement.SelectedMiddleL20TiltCubicSelected

/-! The selected middle operator estimates on all 33 prime intervals. The last
interval uses the physical coherent L21 operator, and the preceding six tilt
choices use their signed chamber bounds. -/

@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot
open Sarkozy.L20Cap Sarkozy.PartV Sarkozy.Labellings


/-- The signed physical form on the last middle interval, retained as an
interface for its intermediate reductions. See `selectedAnalyticRemainders`. -/
structure SelectedAnalyticRemainders : Prop where
  layer : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → 2^45≤p → p<pieceStop 32 → CoherentLayer.RawOrder p

/-- The last middle signed estimate follows from the finite-field Weil input. -/
theorem selectedAnalyticRemainders (w : Target.Weil) : SelectedAnalyticRemainders := by
  refine ⟨fun p _ h3 hp _ => ?_⟩
  exact CoherentLayer.raw_order (by omega) h3 (weilBound_of_target w p (by omega))

theorem individual_ranges : ∀ j : Fin 6, 2^30≤pieceStart (Tilt.Resummed.piece j) ∧
    pieceStop (Tilt.Resummed.piece j)≤2^45 := by decide +kernel

theorem SelectedAnalyticRemainders.toIndividualLowerCoherentLayerEstimates
    (h : SelectedAnalyticRemainders) (w : Target.Weil) (ao : Target.AhlgrenOno) (four : Target.FourCycle) :
    IndividualLowerCoherentLayerEstimates := by
  apply individualLowerCoherentLayer_of_prime_errors w ao four
  · intro j p _ h3 hp _ _ _
    have left := (individual_ranges j).1.trans hp
    have m := L20.Tilted.LinearChamber.mixed_verified left h3 w ao four
    exact ((m.toComplementaryErrors left h3 w ao four).toPrimeRemainders left h3 w ao four).toPrimeErrors left h3 w ao
  · intro p _ h3 hp hs
    have h45 : 2^45≤p := (by decide +kernel : pieceStart 32=2^45) ▸ hp
    let wp := weilBound_of_target w p (by omega : p ≠ 2)
    have linear := CoherentLayer.linear_of_rawOrder (by omega) wp (h.layer p h3 h45 hs)
    have soft := CoherentLayer.soft_of_linear h45 h3 wp four linear
    exact CoherentLayer.selected_of_tilt hp wp (CoherentLayer.tilt_of_soft h45 wp soft)

/-- All middle operator estimates from the named finite-field inputs. -/
theorem individualLowerCoherentLayer_verified (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) : IndividualLowerCoherentLayerEstimates :=
  (selectedAnalyticRemainders w).toIndividualLowerCoherentLayerEstimates w ao four

end Sarkozy.RecordInduction.MiddleRoot
