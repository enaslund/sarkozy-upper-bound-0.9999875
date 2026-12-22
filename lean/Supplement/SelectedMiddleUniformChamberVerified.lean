module

public import Supplement.SelectedMiddleL20UniformSchur
public import Supplement.SelectedMiddleL20UniformClosure

/-! Both sides of the 26 uniform chamber rows are now derived from the actual
finite operators and the recorded rational parameters. Seven tilted chamber
rows and the final coherent layer remain in the middle-root estimate interface. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur.Uniform
open Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.PartV Sarkozy.Recentering
open PrivatePin (fullLaw)

theorem uniform_schur_row {p : ℕ} [Fact p.Prime] (i : Fin 33) (hi : i.val < 26)
    (hp : pieceStart i≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno) : SchurRow i p := by
  intro _ _ h6
  have d := primeRange ((MiddlePrimeInputs.pieceStart_ge i).trans hp)
  exact scalar_closure i hi hp h3 ao h6 _ rfl (d.schur h3 w ao) d.pin_cost

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur.Uniform

namespace Sarkozy.RecordInduction.MiddleRoot
open Sarkozy.PartV

structure TiltedChamberCoherentEstimates : Prop where
  tilted : ∀ (i : Fin 33) (p : ℕ) [Fact p.Prime], 26 ≤ i.val → p % 4 = 3 →
    pieceStart i ≤ p → p < pieceStop i → AtPrime i .chamber p
  coherent : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 →
    pieceStart 32 ≤ p → p < pieceStop 32 → AtPrime 32 .layer p

theorem chamberSchurTiltedEstimates_of_tilted (w : Target.Weil) (ao : Target.AhlgrenOno)
    (h : TiltedChamberCoherentEstimates) : ChamberSchurTiltedEstimates where
  uniform i _ _ hi h3 hX _ := L20.Protected.Features.Schur.Uniform.uniform_schur_row i hi hX h3 w ao
  tilted := h.tilted
  coherent := h.coherent

end Sarkozy.RecordInduction.MiddleRoot
