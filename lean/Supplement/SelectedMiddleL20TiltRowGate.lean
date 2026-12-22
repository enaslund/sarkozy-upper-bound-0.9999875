module

public import Supplement.SelectedMiddleL20TiltRowData

/-! Propagate the six exact row comparisons from their rational endpoints to
all physical primes in the interval; only the signed independent-half
Rayleigh inequality at the retained softened price enters the result. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.SelectedPrice
open Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.PartV
open Protected.PrivatePin (Full fullLaw)
open Tilt.Resummed (piece coefficient Q radius)

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem deletion_scaled (hp : 2^30≤p) {q r Q R τ t : ℝ} (hq : (p:ℝ)⁻¹=q) (hr : (Real.sqrt p)⁻¹=r)
    (hQ : q≤Q) (hR : r≤R) (hτ : 0≤τ) (ht : 0≤t) :
    signedCollision p (ordinary p τ t) (excess p t) ≤ r*deleted Q R τ t := by
  have d := Protected.Features.Schur.Uniform.primeRange (show 2^24≤p by omega)
  have r0 : 0<r := hr ▸ d.radius.pos
  have qsq : q=r^2 := hq ▸ hr ▸ d.square
  have R0 := r0.le.trans hR
  have q0 : 0≤q := qsq ▸ sq_nonneg _
  have Q0 := q0.trans hQ
  have B := balanced_cost hp
  have S := fibre_cost (p:=p) hp
  rw [hr,hq] at B S
  have e : ordinary p τ t=τ+2*t*(2+r)+t^2*(2+r)^2 := by simp [ordinary,one_div,hr]
  have ae : 0≤ordinary p τ t := by rw [e]; positivity
  have be : 0≤excess p t := by unfold excess; positivity
  have A := add_le_add (mul_le_mul_of_nonneg_left B ae) (mul_le_mul_of_nonneg_left S be)
  apply A.trans
  rw [e]
  have E : (τ+2*t*(2+r)+t^2*(2+r)^2)*((96+5240*r)*q)+excess p t*((192+4700*r)*q^2)=
      r*deleted q r τ t := by
    have hpq : (p:ℝ)=q⁻¹ := by rw [←hq,inv_inv]
    have hpr : Real.sqrt p=r⁻¹ := by rw [←hr,inv_inv]
    rw [excess,hpr,hpq,qsq,deleted]
    field_simp
  rw [E]
  apply mul_le_mul_of_nonneg_left _ r0.le
  unfold deleted
  gcongr

def SoftLower (j : Fin 6) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] (f : Full p→ℝ),
    -((soft j:ℝ)*(Real.sqrt p)⁻¹)*nrm (fullLaw p) f^2 ≤ kernelForm (fullLaw p) (fullLaw p)
      (fun x y => Ksoft x y*residualWeight (mixing j) (coefficient j) x y) f f

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem lower_of_soft (j : Fin 6) (hp : pieceStart (piece j)≤p) (h3 : p%4=3) (w : Target.Weil)
    (ao : Target.AhlgrenOno) (four : Target.FourCycle) (hS : SoftLower j p) : Lower (piece j) p := by
  obtain ⟨τ0,τ1,s0,P0,Z0h,m0,gate⟩ := checks j
  obtain ⟨ht,_,hp0⟩ := Tilt.individual_parameters _ (Tilt.Resummed.selected_root j)
  have hp30 := hp0.trans hp
  have hp24 : 2^24≤p := by omega
  let _ := coreT_nonempty (JointRows.PaleyGauss.chi_neg_one h3) (by rw [ZMod.ringChar_zmod_n]; omega)
    (by rw [ZMod.card]; omega)
  let _ : Nonempty (PairT (ZMod p)) := pairT_nonempty
  have h6 : 6≤Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  intro hn f
  let q := (p:ℝ)⁻¹
  let r := (Real.sqrt p)⁻¹
  let qX : ℝ := Q j
  let R : ℝ := radius j
  let t : ℝ := coefficient j
  let τ : ℝ := mixing j
  let s : ℝ := soft j
  let P := prob (fullLaw p) Avoid
  let Z := Z0 (F:=ZMod p) h6
  let m := (graphLaw cut.G hn).expect (individualWeight p (coefficient j))
  let D := signedCollision p (ordinary p τ t) (excess p t)
  let c := deleted qX R τ t
  have q0 : 0≤q := by unfold q; positivity
  have r0 : 0≤r := by unfold r; positivity
  have t0 : 0≤t := by dsimp only [t]; exact_mod_cast ht
  have τ0' : 0≤τ := by dsimp only [τ]; exact_mod_cast τ0
  have τ1' : τ≤1 := by dsimp only [τ]; exact_mod_cast τ1
  have s0' : 0 ≤ s := by dsimp only [s]; exact_mod_cast s0
  have P0' : 0<1-9*qX := by dsimp only [qX]; exact_mod_cast P0
  have Z0' : 0<1-70*qX := by dsimp only [qX]; exact_mod_cast Z0h
  have m0' : 0<weightMass qX t := by dsimp only [qX,t]; unfold weightMass at *; exact_mod_cast m0
  obtain ⟨hqX,hR⟩ := Tilt.Resummed.ranges j hp
  rw [one_div] at hqX hR
  change q≤qX at hqX
  change r≤R at hR
  have hP : 1-9*qX≤P := (sub_le_sub_left (mul_le_mul_of_nonneg_left hqX (by norm_num : (0:ℝ)≤9)) _).trans
    (avoid_floor hp30)
  have hZ : 1-70*qX≤Z := by
    have H := uniform_floor hp24 h3 ao h6
    rw [div_eq_mul_inv] at H
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hqX (by norm_num : (0:ℝ)≤70)) _).trans H
  have hm : weightMass qX t ≤ m := tiltMass_floor j hp h3 (weilBound_of_target w p (by omega)) hn
  have hD := deletion_scaled hp30 rfl rfl hqX hR τ0' t0
  change D≤r*c at hD
  have C0 : 0≤c := by unfold c deleted; positivity [q0.trans hqX,r0.trans hR]
  have M := interpolated_lower_priced (coefficient j) τ (s*r) (unchanged p*r) D τ1' h3 hn h6
    (fun v => (le_abs_self _).trans (residual_deletion_fibre τ t τ0' t0 (by omega) h3
      (weilBound_of_target w p (by omega)) h6 v v)) (unchanged_lower hp24 h3 w ao four hn h6) hS f
  have hOld : unchanged p≤old qX R := by unfold unchanged old; gcongr
  have hA : (s*r)/P+D ≤ r*(s/(1-9*qX)+c) := by
    have B := div_le_div_of_nonneg_left (mul_nonneg s0' r0) P0' hP
    exact (add_le_add B hD).trans_eq (by ring)
  have hC : (s*r/P+D)/Z ≤ r*((s/(1-9*qX)+c)/(1-70*qX)) := by
    have B := div_le_div_of_nonneg_left (mul_nonneg r0 (add_nonneg (div_nonneg s0' P0'.le) C0)) Z0' hZ
    exact ((div_le_div_of_nonneg_right hA (Z0'.le.trans hZ)).trans B).trans_eq (by ring)
  let n := (1-τ)*old qX R+(s/(1-9*qX)+c)/(1-70*qX)
  have hold0 : 0≤old qX R := by unfold old; positivity [q0.trans hqX,r0.trans hR]
  have hn0 : 0≤n := add_nonneg (mul_nonneg (sub_nonneg.mpr τ1') hold0)
    (div_nonneg (add_nonneg (div_nonneg s0' P0'.le) C0) Z0'.le)
  have hN : (1-τ)*(unchanged p*r)+(s*r/P+D)/Z ≤ n*r := by
    have A := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hOld r0) (sub_nonneg.mpr τ1')
    exact (add_le_add A hC).trans_eq (by unfold n; ring)
  have hK := (div_le_div_of_nonneg_right hN (m0'.le.trans hm)).trans
    (div_le_div_of_nonneg_left (mul_nonneg hn0 r0) m0' hm)
  have g' : n/weightMass qX t ≤ ((params (piece j) .chamber).g:ℝ) := by
    have A := Rat.cast_le (K:=ℝ).mpr gate
    simpa [n,c,qX,R,τ,s,t,coefficientPrice,old,weightMass,deleted] using A
  have hK' := hK.trans ((show n*r/weightMass qX t=(n/weightMass qX t)*r by ring).le.trans
    (mul_le_mul_of_nonneg_right g' r0))
  rw [Tilt.Resummed.selected_root]
  exact (mul_le_mul_of_nonneg_right (neg_le_neg hK') (sq_nonneg _)).trans M

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.SelectedPrice
