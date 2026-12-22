module

public import Supplement.UpperBandPrimeGates
public import Supplement.SelectedHistogramLogs
public import Sarkozy.BlockRows.Upper

/-! Directed rational bounds for the logarithm, the inverse square root,
and the three exponential factors in the F5(a) upper row gate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows

open Sarkozy.PartV Sarkozy.BlockRows
open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

structure Scale where
  count : ℚ
  rlo : ℚ
  rhi : ℚ

/-- A bound for the residual exponential obtained from the cubic majorant. -/
def expTail {R : Type} [Field R] (x : R) : R := x+x^2/2+2/9*x^3

structure Row where
  ell : ℚ
  marginal : ℚ
  cF : ℚ
  cE : ℚ
  joint : ℚ
  sqrtV : ℚ

def Scale.Check (s : Scale) (X L : ℕ) : Prop :=
  1 < X ∧ 0 < s.count ∧ (L:ℚ)*(10^25 * denominator X:ℕ) ≤ s.count*(loUnits X:ℕ) ∧
  0 < s.rlo ∧ s.rlo^2*X ≤ 1 ∧ 0 < s.rhi ∧ 1 ≤ s.rhi^2*X

instance (s : Scale) (X L : ℕ) : Decidable (s.Check X L) := by unfold Scale.Check; infer_instance

theorem Scale.sound {s : Scale} {X L : ℕ} (hs : s.Check X L) :
    0 ≤ (L:ℝ)/Real.log X ∧ (L:ℝ)/Real.log X ≤ (s.count:ℝ) ∧
    0 < (s.rlo:ℝ) ∧ (s.rlo:ℝ) ≤ (√(X:ℝ))⁻¹ ∧ (√(X:ℝ))⁻¹ ≤ (s.rhi:ℝ) := by
  obtain ⟨hx,hn,hlog,hl,hlo,hh,hhi⟩ := hs
  have hx' : 1 < (X:ℝ) := by exact_mod_cast hx
  have hs0 := Real.sqrt_pos.mpr (show 0 < (X:ℝ) by linarith)
  have hd : 0 < (10^25 * denominator X : ℕ) := by unfold denominator common; positivity
  have he := (Rat.cast_le (K:=ℝ)).mpr hlog
  push_cast at he
  have hn' : 0 ≤ (s.count:ℝ) := by exact_mod_cast hn.le
  have ll := (log_interval (by omega : 0<X)).1
  have hden : 0 < (10:ℝ)^25*(denominator X:ℝ) := by exact_mod_cast hd
  push_cast at ll
  norm_num1 at hden
  have hc := mul_le_mul_of_nonneg_left ll hn'
  rw [←mul_div_assoc] at hc
  have hcount : (L:ℝ) ≤ (s.count:ℝ)*Real.log X := ((le_div_iff₀ hden).mpr he).trans hc
  have hl' : 0 < (s.rlo:ℝ) := by exact_mod_cast hl
  have hh' : 0 < (s.rhi:ℝ) := by exact_mod_cast hh
  have lo : (s.rlo:ℝ)^2*(X:ℝ) ≤ 1 := by exact_mod_cast hlo
  have hi : 1 ≤ (s.rhi:ℝ)^2*(X:ℝ) := by exact_mod_cast hhi
  have ls : (s.rlo:ℝ)*√(X:ℝ) ≤ 1 := by
    apply (sq_le_sq₀ (mul_nonneg hl'.le hs0.le) zero_le_one).mp
    simpa only [mul_pow,Real.sq_sqrt (le_of_lt (lt_trans zero_lt_one hx')),one_pow] using lo
  have us : 1 ≤ (s.rhi:ℝ)*√(X:ℝ) := by
    apply (sq_le_sq₀ zero_le_one (mul_nonneg hh'.le hs0.le)).mp
    simpa only [mul_pow,Real.sq_sqrt (le_of_lt (lt_trans zero_lt_one hx')),one_pow] using hi
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Real.log_pos hx').le,(div_le_iff₀ (Real.log_pos hx')).mpr hcount,hl',?_,?_⟩
  · rw [←one_div]; exact (le_div_iff₀ hs0).mpr ls
  · rw [←one_div]; exact (div_le_iff₀ hs0).mpr us

def Row.Check (s : Scale) (v : Row) (a : CompletionInput) (t : ℚ) : Prop :=
  let x := s.count*v.ell
  let y := s.count*v.marginal^2*s.rhi^2
  let z := s.count*v.cF*s.rhi
  let H := 1+expTail x
  let V := expTail y
  0 ≤ v.ell ∧ 0 ≤ v.marginal ∧ 0 ≤ v.cF ∧ 0 ≤ v.cE ∧ 0 ≤ a.h ∧ 0 < t ∧
    x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧ t*H ≤ 1 ∧ H+t ≤ a.M ∧ v.cF*s.rhi < 1 ∧ v.cE*s.rhi < 1 ∧
    (v.cF^2+v.cE^2)*s.rhi ≤ v.joint ∧ 0 ≤ v.sqrtV ∧ V ≤ v.sqrtV^2 ∧
    H*(max (v.joint-a.h) 0*s.rhi + (2*v.sqrtV+V)*expTail z) + (H+H^2/t)*V ≤ a.f*s.rlo

instance (s : Scale) (v : Row) (a : CompletionInput) (t : ℚ) : Decidable (v.Check s a t) := by
  unfold Row.Check; infer_instance

end Sarkozy.RecordInduction.UpperPrime.JointRows
