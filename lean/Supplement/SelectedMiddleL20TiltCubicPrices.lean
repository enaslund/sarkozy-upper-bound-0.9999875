module

public import Supplement.SelectedMiddleL20TiltCubicErrors

/-! Exact rational two-by-two certificates for the four physical error
allowances and the selected cubic orders, uniform over each prime interval. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.Prices
open Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.PartV
open Protected.PrivatePin (fullLaw)
open Protected.Features Protected.Features.Schur WeightedRectangle
open Tilt.Resummed (piece)
open Sarkozy.SpectralC (rp)

section Coefficients
variable {K : Type*} [Field K]
def rect (R : K) := 5477225576/1000000000+11200*R^2
def top (R τ t : K) := τ+t^2*(1+4*R^2)+2*t*R^3
def floor (R τ t : K) := τ+t^2*(1-4*R^2)
def coupling (t : K) := 2*t*1715+1100*t^2
def protectedCap (R τ t k g : K) := (top R τ t-k)*(1+380*R^2)*rect R+k*g*(1+32*R)+
    (k*631+2*t*9+3*t^2)*R+(4*t/3)*(101/100*rect R*R)^2
def bulk (R τ t : K) := R*((τ+t^2*(1+4*R^2))*(rect R)^2+coupling t+
    (4*t+1100*t^2*R)^2/(floor R τ t*(1-5*R)^2))
end Coefficients

def G (j : Fin 6) := protectedCap (Tilt.Resummed.radius j) (SelectedPrice.mixing j) (Tilt.Resummed.coefficient j)
  (share j) (cubicRoot j)
def D (j : Fin 6) := bulk (Tilt.Resummed.radius j) (SelectedPrice.mixing j) (Tilt.Resummed.coefficient j)
def B (j : Fin 6) := coupling (Tilt.Resummed.coefficient j)*Tilt.Resummed.radius j

theorem checks : ∀ j : Fin 6,
    let R := Tilt.Resummed.radius j
    let s := floor R (SelectedPrice.mixing j) (Tilt.Resummed.coefficient j)
    0< R ∧ R≤1/32768 ∧ 0 < s ∧ share j≤ s ∧ G j≤ SelectedPrice.soft j ∧ D j≤ SelectedPrice.soft j ∧
      (B j)^2≤(SelectedPrice.soft j-G j)*(SelectedPrice.soft j-D j) := by decide +kernel

theorem castG (j : Fin 6) : (G j:ℝ)=protectedCap (Tilt.Resummed.radius j:ℝ)
    (SelectedPrice.mixing j) (Tilt.Resummed.coefficient j) (share j) (cubicRoot j) := by
  unfold G protectedCap top rect;push_cast;rfl

theorem castD (j : Fin 6) : (D j:ℝ)=bulk (Tilt.Resummed.radius j:ℝ)
    (SelectedPrice.mixing j) (Tilt.Resummed.coefficient j) := by
  unfold D bulk floor rect coupling;push_cast;rfl

theorem castB (j : Fin 6) : (B j:ℝ)=coupling (Tilt.Resummed.coefficient j:ℝ)*(Tilt.Resummed.radius j:ℝ) := by
  unfold B coupling;push_cast;rfl

theorem rational_gate (j : Fin 6) {r a b d : ℝ} (hr : 0≤ r)
    (ha : a≤(G j:ℝ)*r) (hb : |b|≤(B j:ℝ)*r) (hd : d≤(D j:ℝ)*r) :
    twoBlock a d b≤(SelectedPrice.soft j:ℝ)*r := by
  obtain ⟨_,_,_,_,hG,hD,hB⟩ := checks j
  apply Uniform.twoBlock_le_of_det ha hd hb
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hG) hr)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hD) hr)
  have h : (B j:ℝ)^2≤((SelectedPrice.soft j:ℝ)-(G j:ℝ))*((SelectedPrice.soft j:ℝ)-(D j:ℝ)) := by exact_mod_cast hB
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg r)]

/-- The scalar inequalities used to replace the prime by the upper endpoint
of its entire radius interval. -/
structure Bounds (r R τ t k g a c s σ b : ℝ) : Prop where
  rpos : 0< r
  interval : r≤ R
  radius : R≤1/32768
  tau : 0≤τ
  tilt : 0≤ t
  share : 0≤ k
  root : 0≤ g
  cost : 0≤ b
  amin : 1-5*R≤ a
  amax : a≤1+380*R^2
  cmin : 0≤ c
  cmax : c≤ rect R*r
  sigma : σ≤1+4*R^2
  smin : floor R τ t≤ s
  smax : s≤ top R τ t
  fpos : 0< floor R τ t
  kfloor : k≤ floor R τ t

variable {r R τ t k g a c s σ b : ℝ}

theorem boundG (h : Bounds r R τ t k g a c s σ b) :
    (s-k)*a*c+k*g*r*(1+32*r)+(k*631+2*t*9+3*t^2)*r^2+
        (4*t/3)*(r*((1+23*r)/a*c)^2)≤ protectedCap R τ t k g*r := by
  have hr := h.rpos.le
  have R0 := hr.trans h.interval
  have ja : 0<1-5*R := by linarith only [h.radius]
  have a0 := ja.trans_le h.amin
  have cf : 0≤ rect R := by unfold rect;positivity
  have ft : 0≤ s-k := sub_nonneg.mpr (h.kfloor.trans h.smin)
  have fT : 0≤ top R τ t-k := ft.trans (sub_le_sub_right h.smax k)
  have aa : 0≤1+380*R^2 := by positivity
  have old := mul_le_mul (mul_le_mul (sub_le_sub_right h.smax k) h.amax a0.le fT)
    h.cmax h.cmin (mul_nonneg fT aa)
  have cubic := mul_le_mul_of_nonneg_left (show 1+32*r≤1+32*R by linarith only [h.interval])
    (mul_nonneg (mul_nonneg h.share h.root) hr)
  have err : 0≤ k*631+2*t*9+3*t^2 := by positivity [h.share,h.tilt]
  have rem := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.interval hr) err
  have ratio : (1+23*r)/a≤101/100 := by
    apply (div_le_iff₀ a0).mpr
    linarith only [h.interval,h.radius,h.amin]
  have ratio0 : 0≤(1+23*r)/a := by positivity
  have comp := mul_le_mul ratio (h.cmax.trans (mul_le_mul_of_nonneg_left h.interval cf)) h.cmin (by norm_num : (0:ℝ)≤101/100)
  have sq := pow_le_pow_left₀ (mul_nonneg ratio0 h.cmin) comp 2
  have pair := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sq hr)
    (show 0≤4*t/3 by positivity [h.tilt])
  unfold protectedCap
  linarith only [old,cubic,rem,pair]

theorem boundB (h : Bounds r R τ t k g a c s σ b) :
    |coupling t*r^2|≤ coupling t*R*r := by
  have hk : 0≤ coupling t := by unfold coupling;positivity [h.tilt]
  rw [abs_of_nonneg (mul_nonneg hk (sq_nonneg r))]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.interval h.rpos.le) hk]

theorem boundD (h : Bounds r R τ t k g a c s σ b) :
    (τ+t^2*σ)*c^2+coupling t*r^2+(4*t*r+1100*t^2*r^2)^2/(s*a^2+b)≤ bulk R τ t*r := by
  have hr := h.rpos.le
  have R0 := hr.trans h.interval
  have ja : 0<1-5*R := by linarith only [h.radius]
  have a0 := ja.trans_le h.amin
  have cf : 0≤ rect R := by unfold rect;positivity
  have top0 : 0≤τ+t^2*(1+4*R^2) := by positivity [h.tau]
  have tf : τ+t^2*σ≤τ+t^2*(1+4*R^2) := add_le_add le_rfl (mul_le_mul_of_nonneg_left h.sigma (sq_nonneg _))
  have c2 := pow_le_pow_left₀ h.cmin h.cmax 2
  have old := mul_le_mul tf c2 (sq_nonneg c) top0
  have min0 := mul_pos h.fpos (sq_pos_of_pos ja)
  have bound : floor R τ t*(1-5*R)^2≤ s*a^2+b := by
    have x := mul_le_mul h.smin (pow_le_pow_left₀ ja.le h.amin 2) (sq_nonneg _) (h.fpos.le.trans h.smin)
    linarith only [x,h.cost]
  have diff : 4*t+1100*t^2*r≤4*t+1100*t^2*R := by
    linarith only [mul_le_mul_of_nonneg_left h.interval (sq_nonneg t)]
  have pos : 0≤4*t+1100*t^2*r := by positivity [h.tilt]
  have num := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos diff 2) (sq_nonneg r)
  have rat := div_le_div₀ (mul_nonneg (sq_nonneg _) (sq_nonneg r)) num min0 bound
  have err : 0≤ coupling t := by unfold coupling;positivity [h.tilt]
  have pr : 0≤(τ+t^2*(1+4*R^2))*(rect R)^2+coupling t+
      (4*t+1100*t^2*R)^2/(floor R τ t*(1-5*R)^2) := by positivity
  have small := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.interval hr) pr
  unfold bulk
  simp only [div_eq_mul_inv] at rat small ⊢
  linarith only [old,rat,small]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.Prices
