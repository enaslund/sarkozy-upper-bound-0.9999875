module

public import Supplement.SelectedMiddleL20TiltCubicPrices

/-! Four fixed, unweighted prime estimates suffice for all six tilted middle
chamber rows. The six numerical closing gates are proved. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
open Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.PartV
open Protected.PrivatePin (fullLaw)
open Protected.Features Protected.Features.Schur WeightedRectangle
open Tilt.Resummed (piece)
open Sarkozy.SpectralC (rp)

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

private theorem mass_floor (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno) :
    1-5*rp p≤aNorm p := by
  have d := Uniform.primeRange (show 2^24≤p by omega)
  have e := abs_ip_le (coreLaw (F:=ZMod p)) rmass (fun _=>1)
  simp only [ip,mul_one,nrm_one] at e
  have n := (Cuts.abs_expect_le_nrm coreLaw (fun C : CoreT (ZMod p)=>rmass C-1)).trans
    ((mass_variation h3 (by omega) w ao).trans d.dA)
  rw [FiniteLaw.expect_sub,FiniteLaw.expect_const] at n
  change |coreLaw.expect rmass|≤aNorm p at e
  change |coreLaw.expect rmass-1|≤5*rp p at n
  linarith only [(abs_le.mp n).1,(le_abs_self _).trans e]

theorem prime_bounds (j : Fin 6) (hp : pieceStart (piece j)≤p) (h3 : p%4=3) (w : Target.Weil)
    (ao : Target.AhlgrenOno) :
    Prices.Bounds (rp p) (Tilt.Resummed.radius j:ℝ) (SelectedPrice.mixing j) (Tilt.Resummed.coefficient j)
      (share j) (cubicRoot j) (aNorm p) (rectPrice p)
      (PairMeans.coefficientAt p (SelectedPrice.mixing j) (Tilt.Resummed.coefficient j)) (PairMeans.sigma p)
      ((SelectedPrice.soft j:ℝ)*rp p) := by
  let r := rp p
  let R : ℝ := Tilt.Resummed.radius j
  let τ : ℝ := SelectedPrice.mixing j
  let t : ℝ := Tilt.Resummed.coefficient j
  let k : ℝ := share j
  have hp30 := (Tilt.individual_parameters _ (Tilt.Resummed.selected_root j)).2.2.trans hp
  have d := Uniform.primeRange (show 2^24≤p by omega)
  have sq : (p:ℝ)⁻¹=r^2 := d.square
  have r0 : 0<r := d.radius.pos
  have rr : r ≤ R := by simpa only [r,rp,one_div] using (Tilt.Resummed.ranges j hp).2
  obtain ⟨_,Rcap,Fpos,Kcap,_⟩ := Prices.checks j
  have Rcap' : R≤1/32768 := by
    have h : (Tilt.Resummed.radius j:ℝ)≤((1/32768:ℚ):ℝ) := Rat.cast_le.mpr Rcap
    norm_num at h ⊢
    exact h
  have hs : r^2≤R^2 := pow_le_pow_left₀ r0.le rr 2
  have ht : 0 ≤ t := by dsimp only [t];exact_mod_cast (Tilt.individual_parameters _ (Tilt.Resummed.selected_root j)).1
  have sigma := PairSquare.sigma_close hp30
  rw [sq] at sigma
  have ss : PairMeans.sigma p≤1+4*R^2 := by linarith only [(abs_le.mp sigma).1,hs]
  have tt := mul_le_mul_of_nonneg_left ss (sq_nonneg t)
  have ts := mul_le_mul_of_nonneg_left hs (sq_nonneg t)
  have tr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r0.le rr 3) ht
  have floor : Prices.floor R τ t≤PairMeans.coefficientAt p τ t := by
    have q := PairMeans.coefficient_lower (show 2≤p by omega) τ t ht
    simp only [div_eq_mul_inv,sq] at q
    unfold Prices.floor
    linarith only [q,ts]
  have top : PairMeans.coefficientAt p τ t≤Prices.top R τ t := by
    unfold PairMeans.coefficientAt Prices.top
    simp only [one_div,sq,show (Real.sqrt (p:ℝ))⁻¹=r from rfl]
    linarith only [tr,tt]
  refine ⟨r0,rr,Rcap',by exact_mod_cast (SelectedPrice.checks j).1,ht,
    by exact_mod_cast (cubic_checks j).2.2.2.2.1,by exact_mod_cast (cubic_checks j).2.2.1.le,
    mul_nonneg (by exact_mod_cast (SelectedPrice.checks j).2.2.1) r0.le,?_,?_,Real.sqrt_nonneg _,?_,
    ss,floor,top,?_,?_⟩
  · linarith only [rr,mass_floor hp30 h3 w ao]
  · have m : aNorm p≤1+380*r^2 := d.a h3 w ao
    linarith only [m,hs]
  · have c : rectPrice p≤r*(Uniform.leading+11200*r^2) := d.rectangle h3 ao
    unfold Prices.rect
    unfold Uniform.leading at c
    change rectPrice p≤(5477225576/1000000000+11200*R^2)*r
    linarith only [c,mul_le_mul_of_nonneg_left hs r0.le]
  · dsimp only [Prices.floor,τ,t,R] at *;exact_mod_cast Fpos
  · dsimp only [Prices.floor,τ,t,R] at *;exact_mod_cast Kcap

theorem prime_gate (j : Fin 6) (hp : pieceStart (piece j)≤p) (h3 : p%4=3)
    (w : Target.Weil) (ao : Target.AhlgrenOno) : PrimeGate j p := by
  have h := prime_bounds j hp h3 w ao
  have hp30 := (Tilt.individual_parameters _ (Tilt.Resummed.selected_root j)).2.2.trans hp
  have d := Uniform.primeRange (show 2^24≤p by omega)
  have sq : (p:ℝ)⁻¹=rp p^2 := d.square
  apply Prices.rational_gate j h.rpos.le
  · rw [Prices.castG]
    simpa only [exactG,basePrice,pairCost,PairSquare.supMass,sq,rp] using Prices.boundG h
  · rw [Prices.castB]
    simpa only [exactB,Prices.coupling,sq] using Prices.boundB h
  · rw [Prices.castD]
    simpa only [exactD,exactB,Prices.coupling,headCost,headCross,sq,rp] using Prices.boundD h

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem physical_of_prime_errors (j : Fin 6) (hp : pieceStart (piece j)≤p) (h3 : p%4=3)
    (w : Target.Weil) (ao : Target.AhlgrenOno) (four : Target.FourCycle)
    (errors : ∀ [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))], PrimeErrors p) : Lower (piece j) p :=
  physical_of_errors j hp h3 w ao four errors (fun {_ _}=>prime_gate j hp h3 w ao)

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem soft_of_prime_errors (j : Fin 6) (hp : pieceStart (piece j)≤p) (h3 : p%4=3)
    (w : Target.Weil) (ao : Target.AhlgrenOno) (four : Target.FourCycle)
    (errors : ∀ [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))], PrimeErrors p) : SelectedPrice.SoftLower j p :=
  soft_of_errors j hp h3 w ao four errors (fun {_ _}=>prime_gate j hp h3 w ao)

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
