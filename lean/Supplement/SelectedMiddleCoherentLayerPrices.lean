module

public import Supplement.MiddleRootGates

/-! Rational endpoint evaluation of the finite coherent layer price at the selected
parameter (the proposition “Finite layer-cut bound for the coherent law in the fixed
half chart”). The upper endpoint for the radius is rounded outward before evaluation. -/
@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer

section Formula
variable {K : Type*} [Field K]

def tilt : K := 67/40
def eta : K := 1/100
def z : K := 1 + eta + (tilt : K)^2*(13/75)
def gamma (r : K) := 1+1000*r
def h (q : K) := 1-9*q
def density (q : K) := 8/(1-q^2)
def rowCap (q : K) := density q*(1+q)^3
def weightCap (r : K) := eta+(1+tilt*(14+r))^2

/-- Sum of the soft, crossed and exceptional contributions in the paper. -/
def errorCoeff (q r : K) :=
  let L : K := 13/5
  (1100*z+2*tilt*L*100000+tilt^2*200000+10+
    weightCap r*(384*rowCap q+72*(density q)^2*(1+q)^5)+
    9830400*(density q)^2*((1+eta)*q^2+2*tilt*L*q*r+tilt^2*L^2*q))/h q

end Formula

def Q : ℚ := 1 / 2^45
def R : ℚ := 168587394043576127147876 / 10^30

/-- Outward bound on the coefficient multiplying the raw physical remainder. -/
def C : ℚ := 6024981045557729 / 10^9
def M : ℚ := z-C*Q
def E : ℚ := C/M
def A : ℚ := (z*(219/100)*gamma R+C*R)/M
def D : ℚ := (4*z*gamma R+C*R)*R/M

theorem endpoint :
    0 < Q ∧ 0 < R ∧ Q ≤ R^2 ∧ errorCoeff Q R ≤ C ∧ 0 < M ∧ D < 1 ∧
    A + E^2*Q*R ≤ (params 32 .layer).g ∧ E^2*Q/(1-D) ≤ (params 32 .layer).B := by
  decide +kernel

private theorem density_mono {q : ℝ} (hq : 0≤q) (hqQ : q≤(Q:ℝ)) : density q≤density (Q:ℝ) := by
  have hQ : (Q:ℝ)<1 := by norm_num [Q]
  have h1 : q^2≤(Q:ℝ)^2 := pow_le_pow_left₀ hq hqQ 2
  apply div_le_div_of_nonneg_left (by norm_num) _ (by linarith only [h1])
  norm_num [Q]

theorem error_le {q r : ℝ} (hq : 0≤q) (hr : 0≤r) (hqQ : q≤(Q:ℝ)) (hrR : r≤(R:ℝ)) :
    errorCoeff q r ≤ (C:ℝ) := by
  have hQ : (Q:ℝ)^2<1 := by norm_num [Q]
  have hq1 : q^2≤(Q:ℝ)^2 := pow_le_pow_left₀ hq hqQ 2
  have hd : 0≤density q := div_nonneg (by norm_num) (by linarith only [hq1,hQ])
  have hden := density_mono hq hqQ
  have dQ : 0≤density (Q:ℝ) := hd.trans hden
  have t0 : 0≤(tilt:ℝ) := by norm_num [tilt]
  have e0 : 0≤(eta:ℝ) := by norm_num [eta]
  have z0 : 0≤(z:ℝ) := by unfold z; positivity
  have wr : weightCap r≤weightCap (R:ℝ) := by unfold weightCap; gcongr
  have w0 : 0≤weightCap r := by unfold weightCap; positivity
  have mr : rowCap q≤rowCap (Q:ℝ) := by unfold rowCap; gcongr
  have m0 : 0≤rowCap q := by unfold rowCap; positivity
  have wR : 0≤weightCap (R:ℝ) := w0.trans wr
  have Q0 : (0:ℝ)≤Q := hq.trans hqQ
  have rR : (0:ℝ)≤R := hr.trans hrR
  have mQ : 0≤rowCap (Q:ℝ) := m0.trans mr
  have hD : 0<h (Q:ℝ) := by norm_num [h,Q]
  have hD' : h (Q:ℝ)≤h q := by unfold h; linarith only [hqQ]
  calc
    errorCoeff q r ≤ errorCoeff (Q:ℝ) (R:ℝ) := by
      unfold errorCoeff
      dsimp only
      apply div_le_div₀ (by positivity) _ hD hD'
      gcongr
    _ ≤ (C:ℝ) := by
      norm_num [errorCoeff,weightCap,rowCap,density,h,Q,R,C,z,tilt,eta]

theorem prime_radius {p : ℕ} (hp : 2^45≤p) :
    let q := (p:ℝ)⁻¹
    let r := (Real.sqrt p)⁻¹
    0<r ∧ r^2=q ∧ q≤(Q:ℝ) ∧ r≤(R:ℝ) := by
  dsimp only
  have pp : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have hs : 0<(Real.sqrt p)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr pp)
  have he : (Real.sqrt p)⁻¹^2=(p:ℝ)⁻¹ := by rw [inv_pow,Real.sq_sqrt pp.le]
  have hq : (p:ℝ)⁻¹≤(Q:ℝ) := by
    have h' : (2:ℝ)^45≤p := by exact_mod_cast hp
    simpa [Q,one_div] using (inv_anti₀ (by norm_num) h')
  have hQR : (Q:ℝ)≤(R:ℝ)^2 := by exact_mod_cast endpoint.2.2.1
  have hR : 0≤(R:ℝ) := by exact_mod_cast endpoint.2.1.le
  exact ⟨hs, he, hq, by nlinarith only [he,hq,hQR,hR,hs]⟩

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
