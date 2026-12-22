module

public import Supplement.SelectedMiddleL20UniformMass
public import Supplement.SelectedMiddleL20RectanglePrice290

/-! The smaller rectangle is controlled on every selected prime by an explicit
quadratic correction to the leading square root of thirty. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur.Uniform
open Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralC

noncomputable abbrev leading : ℝ := 5477225576/1000000000
noncomputable def cCap (r : ℝ) := r*(leading+11200*r^2)
noncomputable def schurCap (r : ℝ) := r*(leading+4*r+16500*r^2)

/-- A determinant certificate for a two-by-two matrix with separately bounded
diagonals and an off-diagonal bounded in absolute value. -/
theorem twoBlock_le_of_det {G D b g d B E : ℝ}
    (hG : G≤g) (hD : D≤d) (hb : |b|≤B) (hEg : g≤E) (hEd : d≤E)
    (hdet : B^2≤(E-g)*(E-d)) : twoBlock G D b ≤ E := by
  have h1 := (sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2).trans hdet
  have h2 := mul_le_mul (sub_le_sub_left hG E) (sub_le_sub_left hD E)
    (sub_nonneg.mpr hEd) (sub_nonneg.mpr (hG.trans hEg))
  have hR : Real.sqrt ((G-D)^2+4*b^2) ≤ 2*E-G-D := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith,by nlinarith only [h1,h2]⟩
  unfold twoBlock
  linarith only [hR]

variable {p : ℕ} {r : ℝ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] (d : PrimeRange p r)
include d

omit [Nonempty (CoreT (ZMod p))] in
private theorem etaL_eq : etaL (ZMod p)=2*r^2+11*r := by
  simpa only [etaL,eta,ZMod.card] using d.eta_formula

theorem PrimeRange.tau_squared (h3 : p%4=3) (ao : Target.AhlgrenOno) :
    tauG (ZMod p) (meanPlus p)^2 ≤ (30+10700*r^2)*r^2 := by
  have hr := d.radius.pos
  have hq := d.sq_small
  have hD : 0<(1-r^2)^2*(1-2*r^2) := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  have hm : 0 ≤ meanPlus p := le_max_left _ _
  unfold tauG
  rw [etaL_eq d,ZMod.card,d.square,Real.sq_sqrt (by positivity),div_le_iff₀ hD]
  calc
    _ ≤ 2*r^2*(15+44*(3*r^2)+(42+12*(2*r^2+11*r))*(2*r^2+11*r)^2) := by
      gcongr
      exact d.mean h3 ao
    _ = r^2 * (2*(15+44*(3*r^2)+(42+12*(2*r^2+11*r))*(2*r^2+11*r)^2)) := by ring
    _ ≤ r^2 * ((30+10700*r^2)*(1-r^2)^2*(1-2*r^2)) :=
      mul_le_mul_of_nonneg_left (tau_numerator d.radius) (sq_nonneg r)
    _ = _ := by ring

theorem PrimeRange.tau (h3 : p%4=3) (ao : Target.AhlgrenOno) :
    tauG (ZMod p) (meanPlus p) ≤ 5478/1000*r := by
  have hr := d.radius.pos
  exact (abs_le_of_sq_le_sq' ((d.tau_squared h3 ao).trans (tau_upper d.radius)) (by positivity)).2

private theorem cross_exact (N : ℝ) :
    xG (ZMod p) (meanPlus p) N =
      tauG (ZMod p) (meanPlus p)*N + r^3*
        (128*((2*r^2+11*r)+1+16*r^2)/(1-r^2)^2)*
        Real.sqrt ((1-r^2)/(2*(1-2*r^2))) := by
  have hr := d.radius.pos
  have hD : 0<1-r^2 := by linarith only [d.sq_small]
  have hp : (p:ℝ)=(r^2)⁻¹ := by rw [←d.square,inv_inv]
  have hs : Real.sqrt (p:ℝ)=r⁻¹ := by rw [←d.root,inv_inv]
  unfold xG
  rw [etaL_eq d,ZMod.card,d.square,
    show (p:ℝ)*(1-r^2)/(2*(1-2*r^2))=(p:ℝ)*((1-r^2)/(2*(1-2*r^2))) by ring,
    Real.sqrt_mul (Nat.cast_nonneg p),hs,hp]
  field_simp

theorem PrimeRange.cross (h3 : p%4=3) (ao : Target.AhlgrenOno) :
    |xG (ZMod p) (meanPlus p) (nonstarPrice p)| ≤ 1684*r^3 := by
  have hr := d.radius.pos
  have hD : 0<1-r^2 := by linarith only [d.sq_small]
  have hD' : 0 < 2*(1-2*r^2) := by linarith only [d.sq_small]
  have hN0 := nonstar_nonneg d.threshold
  have hN := SmallRectangle.nonstar_290 d.threshold
  rw [d.square] at hN
  have hx1 := (div_le_iff₀ (sq_pos_of_pos hD)).mpr (cross_prefactor d.radius)
  have hx2 := Real.sqrt_le_iff.mpr ⟨(by norm_num : (0:ℝ)≤71/100), (div_le_iff₀ hD').mpr (cross_sqrt d.radius)⟩
  rw [cross_exact d,abs_of_nonneg (by unfold tauG; positivity)]
  calc
    _ ≤ (5478/1000*r)*(290*r^2)+r^3*129*(71/100) := by
      gcongr
      exact d.tau h3 ao
    _ ≤ _ := by nlinarith only [pow_nonneg hr.le 3]

theorem PrimeRange.rectangle (h3 : p%4=3) (ao : Target.AhlgrenOno) : rectPrice p ≤ cCap r := by
  have hr := d.radius.pos
  have hN := SmallRectangle.nonstar_290 d.threshold
  have hN0 := nonstar_nonneg d.threshold
  rw [d.square] at hN
  unfold rectPrice
  apply Real.sqrt_le_iff.mpr
  refine ⟨by unfold cCap leading; positivity,?_⟩
  apply twoBlock_le_of_det (d.tau_squared h3 ao) _ (d.cross h3 ao) (rectangle_diagonal d.radius)
    (rectangle_complement d.radius) (rectangle_determinant d.radius)
  rw [d.root]
  exact pow_le_pow_left₀ (by positivity) (add_le_add (le_rfl (a:=2*r)) hN) 2

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur.Uniform
