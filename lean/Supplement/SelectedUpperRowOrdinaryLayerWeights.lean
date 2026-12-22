module

public import Supplement.SelectedUpperRowOrdinaryLayerCells
public import Sarkozy.JointRows.StarScalarBound

/-! Coefficients of the physical ordinary L star form after scaling the
singleton and two-leaf coordinates by four. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
open Finset Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss
abbrev J := sets2 I
abbrev coeff (d : Bool) (i j : I) : ℝ := (matrix d i j:ℝ)
def arm (T : Finset I) : ℤ := if T.card≤2 then 4 else 1
noncomputable abbrev ws := 4*c
noncomputable abbrev wa (T : Finset I) : ℝ := c*(arm T:ℝ)
abbrev dR (d : Bool) (i j : I) : ℝ := 4*coeff d i j*4
noncomputable abbrev aR (p : ℕ) [Fact p.Prime] (d : Bool) (i : I) (T : Finset I) : ℝ :=
  4*rowParityCoef (p:=p) (coeff d) i T*arm T
abbrev bR (d : Bool) (j : I) (T : Finset I) : ℝ := 4*coefB (coeff d) j T*arm T

theorem ws_pos : 0<ws := by norm_num [ws,c]
theorem wa_pos (T : Finset I) : 0<wa T := by unfold wa c arm; split <;> norm_num

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
