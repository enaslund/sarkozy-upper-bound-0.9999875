module

public import Supplement.SelectedReservedLowArmBound
public import Supplement.SelectedReservedLowPhysicalPrice

/-! Every selected one-layer L row attains its printed physical joint price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
open Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.UpperRecords
variable {p : ℕ} [Fact p.Prime]

theorem reserved_all (k : Fin 310) (lo : (bandOf k).1≤p) (h3 : p%4=3)
    (W : WeilBound (ZMod p)) (moving : Target.MovingRoot) (n : TailNonempty p) :
    MiddleRange.JointEstimate p (LayerCycles.E n) (F n) ((entry k).prices false .L) := by
  have edge := (band_first k).trans lo
  have low := (RowFoldE.band_prices k).1.trans lo
  apply selected_of_product k lo h3 W n (a:=14505/1000+11523*(√(p:ℝ))⁻¹) (by positivity)
  · intro b hb
    apply product_of_features low h3 W b hb
    exact Low.features_of_raw low edge h3 W b hb (Low.raw_verified low h3 W moving b hb edge)
  · apply (low_price edge).trans
    have h := Rat.cast_le (K:=ℝ) |>.mpr (printed_floor k)
    push_cast at h
    exact mul_le_mul_of_nonneg_right h (by positivity)

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
