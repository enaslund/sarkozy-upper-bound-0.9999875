module

public import Supplement.SelectedUpperRootHistoricalDegreeGram
public import Supplement.SelectedUpperRootHistoricalSchur
public import Sarkozy.SpectralD.TailSmall

/-! Scalar Schur tests for the three initial layer intervals. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeBounds
open HistoricalGrid Sarkozy.SpectralC Sarkozy.SpectralD
open Coincidence.Ordered

abbrev I := Sarkozy.HistoricalHigh.Midpoint.Stage

def stage : I → HistoricalGrid.Stage | .s53 => .s53 | .s54 => .s54 | .s55 => .s55
def q (i : I) : ℚ := (scale (stage i):ℚ)⁻¹

def delta (i : I) : ℚ := (Low.err (q i) 20 72+Low.err (q i) 21 72)/(1-Low.err (q i) 20 72)
def cbar : I → ℚ | .s53 => 130 | .s54 => 72 | .s55 => 44
def tau : I → ℚ | .s53 => 27 | .s54 => 59/2 | .s55 => 131/4
def eta : I → ℚ | .s53 => 13 | .s54 => 9 | .s55 => 6
def budget : I → ℚ | .s53 => 3400 | .s54 => 2350 | .s55 => 1900

def prices (i : I) : Prop :=
  0≤q i ∧ Low.err (q i) 20 72<1 ∧ 0≤delta i ∧
  10/10^12 + (100001/100000)*(36*delta i) +36*(100001/100000)*q i≤eta i ∧
  35/10^12+(100001/100000)*q i*36 ≤ 1/10^6 ∧
  R .layer (stage i)/(99999/100000)+(mixed .layer (stage i))^2*q i ≤ cbar i ∧
  0≤cbar i ∧ 0<tau i ∧ 10≤cbar i+tau i-eta i-budget i/tau i ∧
  (cbar i+tau i)/(1-1/10^6)≤MidpointBounds.g .layer i

noncomputable instance (i : I) : Decidable (prices i) := by unfold prices; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem checked (i : I) : prices i := by cases i <;> decide +kernel

theorem floor_eq (i : I) : HistoricalGrid.floor (stage i)=Sarkozy.HistoricalHigh.Midpoint.floor i := by cases i <;> rfl

theorem rate (i : I) {p : ℕ} (hp : HistoricalGrid.floor (stage i)≤p) : rp p≤(q i:ℝ) := by
  simpa only [q,Rat.cast_inv,Rat.cast_natCast] using HistoricalGrid.rate (stage i) hp

end Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeBounds
