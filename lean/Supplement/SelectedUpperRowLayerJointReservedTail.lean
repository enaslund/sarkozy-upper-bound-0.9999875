module

public import Supplement.SelectedUpperRowLayerJointCovariance
public import Supplement.SelectedUpperRowLayerJointVerifiedCovariance
public import Supplement.SelectedUpperRowLayerJointPinIntegers

/-! The printed physical one-layer reserved-L joint row for primes at least 10^24. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
open Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.UpperRecords
variable {p : ℕ} [Fact p.Prime]

theorem reserved_above (k : Fin 310) (lo : (bandOf k).1≤p) (hp : 10^24≤p)
    (h3 : p%4=3) (W : WeilBound (ZMod p)) (n : TailNonempty p) :
    MiddleRange.JointEstimate p (LayerCycles.E n) (F n) ((entry k).prices false .L) :=
  selected_of_covariance_above pin_gate k lo hp h3 W n (fun b hb=>verified_covariance _ h3 W b hb)

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
