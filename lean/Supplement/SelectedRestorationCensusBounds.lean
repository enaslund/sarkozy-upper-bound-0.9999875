module

public import Supplement.SelectedRestorationClipping
public import Supplement.SelectedRestorationCensusData

/-! Certified exponentials and nonroot masses for the paper's 33 assigned
restoration caps. Each mass uses the public completion record and the original
outward rounding to 30 decimal places. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Restoration.Census

open Sarkozy.Certificates Sarkozy.PartV Sarkozy.MiddleRecords

def expScale : ℕ := 10^12
def massScale : ℕ := 10^30
def exponent (final : Bool) : ℚ := if final then 1814179/2000000000 else baseline
def low (final : Bool) (i : Fin 33) := if final then (data i).finalLo else (data i).baseLo
def high (final : Bool) (i : Fin 33) := if final then (data i).finalHi else (data i).baseHi

def radius (i : Fin 33) : ℚ := 1 / (CompletionData.record i).start.sqrt

def nonrootQ (i : Fin 33) : ℚ :=
  let R := CompletionData.record i
  let t := radius i
  (5*R.wD+R.vL)*t + (6*R.wR+5*R.vD)*t^2 + (2*R.wC+6*R.vR)*t^3 + 2*R.vC*t^4

theorem nonroot_physical (i : Fin 33) :
    (nonrootQ i : ℝ) = midPoly (pieceWeights i) (radius i : ℝ)-1 := by
  rw [Variance.nonroot_mass_eq]
  dsimp only [pieceWeights,CompletionRecord.weights,CompletionRecord.w,CompletionRecord.v,nonrootQ]
  push_cast
  ring

theorem masses_checked : ∀ i : Fin 33, massScale ≤ (data i).mass ∧
    (data i).mass = massScale + ⌈(massScale:ℚ)*nonrootQ i⌉₊ := by decide +kernel

def witness (final : Bool) (i : Fin 33) : ExpWitness :=
  ⟨2,18,(low final i:ℚ)/expScale,(high final i:ℚ)/expScale⟩

def box (final : Bool) (i : Fin 33) : Interval :=
  ⟨((low final i:ℚ)/expScale)^2,((high final i:ℚ)/expScale)^2⟩

set_option maxRecDepth 100000 in
theorem boxes_checked : ∀ i : Fin 33, ∀ final : Bool,
    (witness final i).Valid (2*exponent final*(data i).logCap) (box final i) := by
  unfold ExpWitness.Valid
  decide +kernel

noncomputable def cap (final : Bool) (i : Fin 33) : ℝ :=
  Real.exp (2*(exponent final:ℝ)*((data i).logCap:ℝ))

theorem cap_interval (final : Bool) (i : Fin 33) :
    ((low final i:ℝ)^2 ≤ (expScale:ℝ)^2*cap final i) ∧
    ((expScale:ℝ)^2*cap final i ≤ (high final i:ℝ)^2) := by
  obtain ⟨lo,hi⟩ := ExpWitness.sound (boxes_checked i final)
  dsimp only [box,Interval.Contains] at lo hi
  push_cast at lo hi
  change _ ≤ _ * Real.exp _ ∧ _ * Real.exp _ ≤ _
  have h : (0:ℝ) < (expScale:ℝ)^2 := by norm_num [expScale]
  rw [div_pow] at lo hi
  exact ⟨(div_le_iff₀ h).mp lo |>.trans_eq (mul_comm _ _),
    (mul_comm _ _).trans_le ((le_div_iff₀ h).mp hi)⟩

end Sarkozy.RecordInduction.Selected.Restoration.Census
