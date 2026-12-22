module

public import Supplement.SelectedMiddleL20TiltSquareBlocks

/-! For the actual interpolating root, the protected square residual
costs at most 3/p. The core/private mixed block vanishes exactly. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairSquare
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PositiveRoots
open Protected.PrivatePin (fullLaw)
open Protected.Features Protected.Features.Schur WeightedRectangle
variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def errorKernel (x y : Full p) := Ksoft x y*(sqMean score x y-PairMeans.sigma p)

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem error_symm (x y : Full p) : errorKernel x y=errorKernel y x := by
  simp only [errorKernel,sqMean,Fin.sum_univ_three,score_swap _ x y,Ksoft]
  rw [show Fin.rev (0:Fin 3)=2 from rfl,show Fin.rev (1:Fin 3)=1 from rfl,show Fin.rev (2:Fin 3)=0 from rfl]
  ring

theorem error_form (f g : Full p→ℝ) :
    let A := kernelForm (fullLaw p) (fullLaw p)
    A errorKernel f g=(A (coreKernel (weight p) false) f g+
      A (privateKernel (weight p)) f g+A (coreKernel (weight p) true) f g)/3 := by
  dsimp only
  let V (j : Fin 3) (x y : Full p) := Ksoft x y*weight p (score j x y)
  have e : errorKernel (p:=p)=fun x y=>(1/3:ℝ)*(V 0 x y+V 1 x y+V 2 x y) := by
    funext x y; simp only [sqMean,errorKernel,weight,V,Fin.sum_univ_three]; ring
  rw [e,kernelForm_smul,Layer.kernelForm_add_kernel,Layer.kernelForm_add_kernel]
  let T := kernelForm (fullLaw p) (fullLaw p) (V 0) f g+
    kernelForm (fullLaw p) (fullLaw p) (V 1) f g+
    kernelForm (fullLaw p) (fullLaw p) (V 2) f g
  change (1/3:ℝ)*T = T/3
  ring

theorem mixed_zero (h3 : p%4=3) (ha : aNorm p≠0) (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) errorKernel (coreLift u) (pairLift v)=0 := by
  have m : PairMeans.mean p (weight p)=0 := by
    unfold PairMeans.mean weight
    simp only [FiniteLaw.expect_sub,FiniteLaw.expect_const,PairMeans.ordered h3 (fun z=>z^2), (PairMeans.moments (p:=p) (by omega)).2,sub_self]
  rw [error_form]
  simp only [mixed_core h3 ha,mixed_private h3 ha,m,mul_zero,zero_mul,zero_add,zero_div]

private theorem protected_poly {r : ℝ} (h : Small r) :
    (2/3:ℝ)*(4+2*r^2*(1-r^2))*(1+23*r)^2≤3*(1-r^2) := by tilted_polynomial

omit [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem protected_price (hp : 2^30≤p) : (2/3:ℝ)*price p*(supMass p)^2≤3*(p:ℝ)⁻¹ := by
  let r := (Real.sqrt (p:ℝ))⁻¹
  have h : Small r := small_of_prime hp
  have d := Schur.Uniform.primeRange (show 2^24≤p by omega)
  have pos : 0<1-r^2 := by dsimp only [r]; linarith only [d.sq_small]
  have ratio : (2/3:ℝ)*(4/(1-r^2)+2*r^2)*(1+23*r)^2≤3 := by
    field_simp
    linarith only [protected_poly h]
  unfold price supMass
  rw [one_div,d.square]
  change (2/3:ℝ)*((4/(1-r^2)+2*r^2)*r^2)*(1+23*r)^2≤3*r^2
  nlinarith only [mul_le_mul_of_nonneg_right ratio (sq_nonneg r)]

theorem protected_lower (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) (hv : pairLaw.expect v=0) :
    -(3*(p:ℝ)⁻¹)*nrm (fullLaw p) (coreLift u+pairLift v)^2≤
      kernelForm (fullLaw p) (fullLaw p) errorKernel (coreLift u+pairLift v) (coreLift u+pairLift v) := by
  let a := aNorm p
  let c := rectPrice p
  let r := (Real.sqrt (p:ℝ))⁻¹
  let ν := fullLaw p
  let A := kernelForm ν ν errorKernel
  let L := coreLift u
  let R := pairLift v
  have hW := weilBound_of_target w p (by omega)
  have d := Schur.Uniform.primeRange (show 2^24≤p by omega)
  have hS : Small r := small_of_prime hp
  have am : 1-5*r ≤ a := by
    have e := abs_ip_le (coreLaw (F:=ZMod p)) rmass (fun _=>1)
    simp only [ip,mul_one,nrm_one] at e
    have n := (Cuts.abs_expect_le_nrm coreLaw (fun C : CoreT (ZMod p)=>rmass C-1)).trans
      ((mass_variation h3 (by omega) w ao).trans d.dA)
    rw [FiniteLaw.expect_sub,FiniteLaw.expect_const] at n
    change |coreLaw.expect rmass|≤a at e
    change |coreLaw.expect rmass-1|≤5*r at n
    linarith only [(abs_le.mp n).1,(le_abs_self _).trans e]
  have ha : 0<a := by linarith only [am,hS.2]
  have cc : c≤a := by
    have h := d.rectangle h3 ao
    change c≤r*(Schur.Uniform.leading+11200*r^2) at h
    have s : Schur.Uniform.leading+11200*r^2≤6 := by unfold Schur.Uniform.leading; linarith only [d.sq_small]
    linarith only [h,mul_le_mul_of_nonneg_left s hS.1.le,hS.2,am]
  have c0 : 0≤c := Real.sqrt_nonneg _
  let M := supMass p
  have m0 : 0≤M := by unfold M supMass; positivity
  have eq : M/a*c≤M := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ha]
    exact mul_le_mul_of_nonneg_left cc m0
  have m2 := pow_le_pow_left₀ (mul_nonneg (div_nonneg m0 ha.le) c0) eq 2
  have pc (side) := (abs_le.mp (core_cost hp h3 hW four side u)).1
  have pv (side) := (abs_le.mp (pair_cost hp h3 hW four side ha (rectangle_bound (by omega) h3 w four) v hv)).1
  have pl := private_simple h3 four u (fun _=>1)
  have pr := private_simple h3 four Schur.unitCore v
  rw [←core_lift_eq] at pl
  rw [←pair_lift_eq] at pr
  have l0 : -((2/3:ℝ)*price p*M^2)*nrm coreLaw u^2≤A L L := by
    dsimp only [A,L,ν];rw [error_form]
    linarith only [pc false,pc true,pl]
  have r0 : -((2/3:ℝ)*price p*M^2)*nrm pairLaw v^2≤A R R := by
    dsimp only [A,R,ν];rw [error_form]
    have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m2 (price_nonnegative (p:=p))) (sq_nonneg (nrm pairLaw v))
    change price p*(supMass p/aNorm p*rectPrice p)^2*nrm pairLaw v^2≤price p*M^2*nrm pairLaw v^2 at z
    linarith only [pv false,pv true,pr,z]
  have zero : A L R=0 := mixed_zero h3 ha.ne' _ _
  have zero' : A R L=0 := (kernelForm_symm_of ν errorKernel error_symm R L).trans zero
  rw [lift_norm ha.ne' u v hv]
  change _≤A (L+R) (L+R)
  simp only [map_add,LinearMap.add_apply,zero,zero',add_zero,zero_add]
  have z := mul_le_mul_of_nonneg_right (protected_price (p:=p) hp) (add_nonneg (sq_nonneg (nrm coreLaw u)) (sq_nonneg (nrm pairLaw v)))
  change (2/3:ℝ)*price p*M^2*(_+_)≤_ at z
  linarith only [l0,r0,z]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairSquare
