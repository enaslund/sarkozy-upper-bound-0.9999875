module

public import Supplement.SelectedUpperRootHistoricalLowLayerForms
public import Supplement.HighRootActive

/-! Exact high-band prices obtained from the last graded low receipt or
the selected high receipt. The offsets are measured in units of 1/256 band start. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Window

open HistoricalGrid Coincidence.Ordered Sarkozy.HistoricalHigh.LowInterpolation Sarkozy.UpperCapsPaper.StarPivot
open Sarkozy.SpectralC

abbrev I := Fin 4

def stage (i : I) : Stage := (#v[Stage.s52,.s53,.s54,.s55]).get i

def offset (c : Cut) (i : I) : ℕ := match c with
  | .chamber => (#v[0,12,0,0]).get i
  | .layer => (#v[0,14,24,11]).get i

def start (c : Cut) (i : I) : ℕ := (256+offset c i)*2^(44+i.val)
def radius (c : Cut) (i : I) : ℚ := (Nat.sqrt (start c i):ℚ)⁻¹
def R (c : Cut) (i : I) : ℚ :=
  let a : Vector ℕ 4 := match c with | .chamber => #v[270166,153410,91492,57598] | .layer => #v[224053,121696,66293,41715]
  (a.get i:ℚ)/1000

def idx (i : I) : Fin 9 := ⟨i.val,by omega⟩

noncomputable def g (c : Cut) (i : I) : ℚ := match c with
  | .chamber => (highRow (idx i)).g | .layer => (params (highBand (idx i)) .layer).g

def upperCoef (c : Cut) (i : I) (k : ℕ) : ℕ := Sarkozy.HistoricalHigh.upper (histCut c) (anchorIndex (stage i)) k

def highUnit {K : Type*} [Semiring K] (c : Cut) (i : I) (r : K) : K :=
  (upperCoef c i 2:K)*r+(upperCoef c i 3:K)*r^2+(upperCoef c i 4:K)*r^3

def normalized (c : Cut) (i : I) {K : Type*} [Field K] [CharZero K] (r : K) : K :=
  if i.val<2 then LowKernel.unit c 300 r/(Sharp.divisor (histCut c) 300:K) else highUnit c i r

def single (c : Cut) (q : ℚ) : ℚ :=
  match c with | .chamber => Low.profileProduct .chamber q 0 | .layer => LayerOrder.product q

def collision (c : Cut) (i : I) : ℚ := Low.coefficientWith c (radius c i) (single c (radius c i))

def z (c : Cut) (i : I) : ℚ := 1-2*(meanPrice c:ℚ)*(radius c i)^2-(R c i)*(radius c i)
def mix (c : Cut) (i : I) : ℚ := (1500+R c i)/z c i
def eps (c : Cut) (i : I) : ℚ := R c i*radius c i/z c i

def checked (c : Cut) (i : I) : Prop :=
  0 ≤ R c i ∧ 0≤collision c i ∧ Low.err (radius c i) 10 36 < 1 ∧
    normalized c i (radius c i)+collision c i*radius c i ≤ R c i ∧
    0<z c i ∧ eps c i < 1 ∧ 0≤g c i ∧
    rawPrice c*(1+featurePrice*radius c i)+R c i ≤ g c i*z c i ∧
    R c i+(mix c i)^2*radius c i*z c i ≤ g c i*z c i

noncomputable instance (c : Cut) (i : I) : Decidable (checked c i) := by unfold checked; infer_instance

set_option maxRecDepth 50000 in
set_option maxHeartbeats 3000000 in
theorem prices (c : Cut) : ∀ i : I,checked c i := by cases c <;> decide +kernel

theorem floors (c : Cut) (i : I) : 2^52≤ start c i ∧ Band.start 300≤ start c i ∧ floor (stage i) ≤ start c i := by
  have h : ∀ c : Cut,∀ i : I, 2^52≤ start c i ∧ Band.start 300≤ start c i ∧ floor (stage i)≤ start c i := by
    intro c; cases c <;> decide +kernel
  exact h c i

theorem rate (c : Cut) (i : I) {p : ℕ} (hp : start c i≤p) : rp p ≤ (radius c i:ℝ) := by
  have hf : (0:ℝ)<Nat.sqrt (start c i) := by
    exact_mod_cast Nat.sqrt_pos.mpr ((show 0<2^52 by decide).trans_le (floors c i).1)
  have hs : (Nat.sqrt (start c i):ℝ)≤Real.sqrt p := by
    apply (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr
    exact_mod_cast (show Nat.sqrt (start c i)^2≤p by rw [pow_two]; exact (Nat.sqrt_le _).trans hp)
  simpa only [radius,rp,Rat.cast_inv,Rat.cast_natCast] using inv_anti₀ hf hs

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Window
