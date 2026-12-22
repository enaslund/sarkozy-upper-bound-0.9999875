module

public import Supplement.SelectedUpperRootHistoricalMidpointNorm
public import Supplement.SelectedUpperRootHistoricalMidpointFrame
public import Supplement.SelectedUpperRootHistoricalWindowData

/-! Scalar inequalities in the physical lower bound at all three early
high anchors, with the midpoint interpolation and paired star frame. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.MidpointBounds
open Coincidence.Ordered HistoricalGrid Sarkozy.SpectralC
open Sarkozy.HistoricalHigh

def idx : Midpoint.Stage → Window.I | .s53 => 1 | .s54 => 2 | .s55 => 3

def shift : Cut → Midpoint.Stage → ℕ | .chamber,_ => 0 | .layer,.s53 => 66 | .layer,.s54 => 341 | .layer,.s55 => 67

def start (c : Cut) (i : Midpoint.Stage) : ℕ := Midpoint.floor i + shift c i*(Midpoint.floor i/4096)
def radius (c : Cut) (i : Midpoint.Stage) : ℚ := (Nat.sqrt (start c i):ℚ)⁻¹
def R (c : Cut) (i : Midpoint.Stage) : ℚ := match c,i with
  | .chamber,.s53 => 1537332/10000 | .chamber,.s54 => 912358/10000 | .chamber,.s55 => 568057/10000
  | .layer,.s53 => 1218239/10000 | .layer,.s54 => 665106/10000 | .layer,.s55 => 418543/10000

noncomputable def g (c : Cut) (i : Midpoint.Stage) : ℚ := Window.g c (idx i)

def collision (c : Cut) (i : Midpoint.Stage) : ℚ := Low.coefficientWith c (radius c i) (Window.single c (radius c i))
def z (c : Cut) (i : Midpoint.Stage) : ℚ := 1-2*(meanPrice c:ℚ)*(radius c i)^2-R c i*radius c i
def mix (c : Cut) (i : Midpoint.Stage) : ℚ := (1500+R c i)/z c i
def eps (c : Cut) (i : Midpoint.Stage) : ℚ := R c i*radius c i/z c i

def checked (c : Cut) (i : Midpoint.Stage) : Prop :=
  0≤R c i ∧ 0≤collision c i ∧ Low.err (radius c i) 10 36<1 ∧
  Midpoint.unit (histCut c) i (radius c i)/Midpoint.divisor (histCut c) i+collision c i*radius c i ≤ R c i ∧
  0<z c i ∧ eps c i<1 ∧ 0≤g c i ∧
  MidpointFrame.raw c*(1+(MidpointFrame.feature c:ℚ)*radius c i)+R c i≤g c i*z c i ∧
  R c i+(mix c i)^2*radius c i*z c i≤g c i*z c i

noncomputable instance (c : Cut) (i : Midpoint.Stage) : Decidable (checked c i) := by unfold checked; infer_instance

set_option maxRecDepth 60000 in
set_option maxHeartbeats 3000000 in
theorem prices (c : Cut) (i : Midpoint.Stage) : checked c i := by cases c <;> cases i <;> decide +kernel

theorem at_floor (c : Cut) (i : Midpoint.Stage) : Midpoint.floor i ≤ start c i := Nat.le_add_right ..

theorem rate (c : Cut) (i : Midpoint.Stage) {p : ℕ} (hp : start c i≤p) : rp p ≤ (radius c i:ℝ) := by
  have h2 : 2^52≤Midpoint.floor i := by cases i <;> decide +kernel
  have hf : (0:ℝ)<Nat.sqrt (start c i) := by
    exact_mod_cast Nat.sqrt_pos.mpr ((show 0<2^52 by decide).trans_le (h2.trans (at_floor c i)))
  have hs : (Nat.sqrt (start c i):ℝ)≤Real.sqrt p := by
    apply (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr
    exact_mod_cast (show Nat.sqrt (start c i)^2≤p by rw [pow_two]; exact (Nat.sqrt_le _).trans hp)
  simpa only [radius,rp,Rat.cast_inv,Rat.cast_natCast] using inv_anti₀ hf hs

end Sarkozy.RecordInduction.UpperPrime.RootFrame.MidpointBounds
