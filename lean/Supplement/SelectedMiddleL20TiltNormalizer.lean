module

public import Supplement.SelectedMiddleL20TiltFibreScalars
public import Supplement.SelectedMiddleRootTiltGates

/-! A loss of at most (152t²+145t)/p in the actual individual-square weight
mass, obtained directly from its first two score moments. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
open Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.PartV
open Protected.PrivatePin (fullLaw)

theorem h_weight {u q r : ℝ} (hu : 0≤u) (hq0 : 0≤q) (hq : q≤1/2^30) (hr0 : 0≤r) (hr : r≤1/2^15) :
    1+u^2-(152*u^2+145*u)*q ≤ Layer.zI u q r := by
  have hD : (999:ℝ)/1000 ≤ 1-q := by linarith only [hq]
  have h36 : (999:ℝ)/1000 ≤ 1-36*q := by linarith only [hq]
  have hr' : r≤1/32000 := by linarith only [hr]
  have h1 : 2*q/(1-q)≤201/100*q := by
    apply (div_le_iff₀ (by linarith only [hD])).mpr
    linarith only [mul_le_mul_of_nonneg_left hD (by positivity : 0≤201/100*q),hq0]
  have h2 : 2*q*r/(1-q)≤3*q*r := by
    apply (div_le_iff₀ (by linarith only [hD])).mpr
    linarith only [mul_le_mul_of_nonneg_left hD (by positivity : 0≤3*q*r),mul_nonneg hq0 hr0]
  have hzero : Layer.h0 q r ≤145/2*q := by
    apply (div_le_iff₀ (by linarith only [h36] : 0<1-36*q)).2
    linarith only [mul_le_mul_of_nonneg_left hr' hq0,h2,mul_le_mul_of_nonneg_left h36 (by positivity : 0≤145/2*q),hq0]
  have hb : Layer.BH r^2≤401/100 := (pow_le_pow_left₀ (by positivity : 0≤2+r)
    (add_le_add_right hr 2) 2).trans (by norm_num)
  have hs : 4*q+36*q*Layer.BH r^2+2*q/(1-q)≤152*q := by
    linarith only [h1,mul_le_mul_of_nonneg_left hb (by positivity : 0≤36*q),hq0]
  unfold Layer.zI
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg u),mul_le_mul_of_nonneg_left hzero (by positivity : 0≤2*u)]

variable {p : ℕ} [Fact p.Prime]

theorem tiltMass_floor (j : Fin 6) (hp : pieceStart (Tilt.Resummed.piece j)≤p) (h3 : p%4=3)
    (w : WeilBound (ZMod p)) (hn : (injLabellings (ZMod p) cut.G).Nonempty) :
    let t : ℝ := Tilt.Resummed.coefficient j
    1+t^2-(152*t^2+145*t)*(Tilt.Resummed.Q j:ℝ) ≤
      (graphLaw cut.G hn).expect (individualWeight p (Tilt.Resummed.coefficient j)) := by
  let t : ℝ := Tilt.Resummed.coefficient j
  obtain ⟨hu,_,hp0⟩ := Tilt.individual_parameters _ (Tilt.Resummed.selected_root j)
  have ht : 0≤t := by dsimp only [t]; exact_mod_cast hu
  have hp30 := hp0.trans hp
  obtain ⟨hq0,hq,hr0,hr,_⟩ := Layer.qr_of_ge (show (2:ℝ)^30 ≤ p by exact_mod_cast hp30)
  have Q := (Tilt.Resummed.ranges j hp).1
  have H := h_weight ht hq0 hq hr0 hr
  change 1+t^2-_≤_
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left Q (by positivity : 0≤152*t^2+145*t)) _).trans
    (H.trans (Tilt.individual_mass (by omega) h3 w hn _ hu))

theorem avoid_floor [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] (hp : 2^30≤p) :
    1-9*(p:ℝ)⁻¹≤prob (fullLaw p) Avoid := by
  have d := Protected.Features.Schur.Uniform.primeRange (show 2^24≤p by omega)
  let r := (Real.sqrt p)⁻¹
  have hr : 0<r := d.radius.pos
  have hq : r^2≤1/4096^2 := d.sq_small
  have hD : 0<1-r^2 := by linarith only [hq]
  have hpq : (p:ℝ)=(r^2)⁻¹ := by dsimp only [r]; rw [←d.square,inv_inv]
  have E : prob (fullLaw p) Avoid=(1-4*r^2)*(1-5*r^2)/(1-r^2) := by rw [fullLaw,hP_eq,ZMod.card,hpq]; field_simp
  rw [E,show (p:ℝ)⁻¹=r^2 from d.square,le_div_iff₀ hD]
  nlinarith only [sq_nonneg r,sq_nonneg (r^2)]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
