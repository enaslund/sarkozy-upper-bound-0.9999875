module

public import Supplement.SelectedMiddleL20TiltPairCompression
public import Supplement.SelectedMiddleL20TiltCenteredInteraction

/-! An explicit signed comparison on the protected core/private spaces. It
retains the private positive linear score and the exact mixed rectangle.
The only discarded negative contribution is at most (4t/3) r (a∞c/a₂)². -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PositiveRoots
open Protected.PrivatePin (fullLaw)
open Protected.Features Protected.Features.Schur WeightedRectangle

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem simple_rectangle (f : CoreT (ZMod p)→ℝ) (g : PairT (ZMod p)→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) Ksoft (simple f g) (simple f g)=
      ip coreLaw f (recOp pairLaw Rk g)^2 := by
  let α := coreLaw (F:=ZMod p)
  let h (C : CoreT (ZMod p)) := f C*recOp pairLaw Rk g C
  have eq := core_factor α pairLaw Rk (fun _ _=>1) f f g g
  simp only [mul_one] at eq
  refine eq.trans ?_
  have e (C D : CoreT (ZMod p)) : f C*f D*(recOp pairLaw Rk g C*recOp pairLaw Rk g D)=h C*h D := by
    dsimp only [h];ring
  simp only [e,FiniteLaw.expect_const_mul,FiniteLaw.expect_mul_const]
  change α.expect h*α.expect h=(α.expect h)^2;ring

theorem soft_P (h3 : p%4=3) (ha : aNorm p≠0) (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ)
    (hu : ip coreLaw rmass u=0) (hv : pairLaw.expect v=0) :
    kernelForm (fullLaw p) (fullLaw p) Ksoft (coreLift u+pairLift v) (coreLift u+pairLift v)=
      2*aNorm p*ip coreLaw u (recOp pairLaw Rk v) := by
  let ν := fullLaw p
  let A := kernelForm ν ν Ksoft
  let X := coreLift u
  let Y := pairLift v
  have z : A X X=0 := by
    change kernelForm ν ν Ksoft (coreLift u) (coreLift u)=0
    rw [PairSquare.core_lift_eq,simple_rectangle,show recOp pairLaw Rk (fun _=>1)=rmass (F:=ZMod p) from funext rec_one,
      ip_comm,hu];ring
  have y : A Y Y=0 := by
    change kernelForm ν ν Ksoft (pairLift v) (pairLift v)=0
    rw [PairSquare.pair_lift_eq,simple_rectangle,←ip_recAdj]
    have e : recAdj coreLaw Rk (unitCore (p:=p))=fun _=>aNorm p := funext (adj_unit h3 ha)
    simp only [e,ip,FiniteLaw.expect_const_mul,hv,mul_zero];norm_num
  have c := mixed_core h3 ha (fun _=>1) false u v
  rw [show coreKernel (p:=p) (fun _=>1) false=Ksoft from funext (fun x=>funext (fun y=>mul_one (Ksoft x y)))] at c
  simp only [mul_one,PairMeans.mean,FiniteLaw.expect_const] at c
  have s : A Y X=A X Y := kernelForm_symm_of ν _ (fun x y=>by unfold Ksoft;ring) Y X
  change A (X+Y) (X+Y)=_
  simp only [map_add,LinearMap.add_apply,s,z,y]
  change A X Y=aNorm p*ip coreLaw u (recOp pairLaw Rk v) at c
  rw [c];ring

theorem score_mixed (h3 : p%4=3) (ha : aNorm p≠0) (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) linearScore (coreLift u) (pairLift v)=
      (aNorm p*(1/(p:ℝ)*(1/Real.sqrt p)))*ip coreLaw u (recOp pairLaw Rk v) := by
  rw [average_score];simp only [mixed_core h3 ha,mixed_private h3 ha,(PairMeans.moments (p:=p) (by omega)).1];ring

noncomputable def protectedModel (τ t : ℝ) (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) :=
  let z := fun C=>u C*rmass C
  let B := kernelForm coreLaw coreLaw
  2*aNorm p*PairMeans.coefficientAt p τ t*ip coreLaw u (recOp pairLaw Rk v)+
    (2*t/3)*(B (coreCross false) z z+B (coreCross true) z z+
      aNorm p^2*kernelForm pairLaw pairLaw pairScoreK v v)

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem score_symm (x y : Full p) : linearScore x y=linearScore y x := by
  simp only [linearScore,etaBar,Fin.sum_univ_three,score_swap _ x y,Ksoft]
  rw [show Fin.rev (0:Fin 3)=2 from rfl,show Fin.rev (1:Fin 3)=1 from rfl,show Fin.rev (2:Fin 3)=0 from rfl]
  ring

theorem protected_compression (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (four : Target.FourCycle)
    (τ t : ℝ) (ht : 0≤t) (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ)
    (hu : ip coreLaw rmass u=0) (hv : pairLaw.expect v=0) :
    protectedModel τ t u v-(4*t/3)*pairCost p*(nrm pairLaw v)^2 ≤
      kernelForm (fullLaw p) (fullLaw p) (linearKernel τ t) (coreLift u+pairLift v) (coreLift u+pairLift v) := by
  let ν := fullLaw p
  let A := kernelForm ν ν linearScore
  let X := coreLift u
  let Y := pairLift v
  let z := fun C=>u C*rmass C
  let B := kernelForm (coreLaw (F:=ZMod p)) (coreLaw (F:=ZMod p))
  let k := ip coreLaw u (recOp pairLaw Rk v)
  let a := aNorm p
  let q := 1/(p:ℝ)*(1/Real.sqrt p)
  have ha := point_mass (show 1024≤p by omega) h3 w
  have c : (B (coreCross false) z z+B (coreCross true) z z)/3≤A X X := by
    change _≤kernelForm ν ν linearScore (coreLift u) (coreLift u)
    rw [average_score,core_core,core_core]
    linarith only [private_core_positive u]
  have v0 (side) := (abs_le.mp (core_pair hp h3 w four side v hv)).1
  have b : (a^2*kernelForm pairLaw pairLaw pairScoreK v v-2*pairCost p*(nrm pairLaw v)^2)/3≤A Y Y := by
    change _≤kernelForm ν ν linearScore (pairLift v) (pairLift v)
    rw [average_score,private_pair h3 ha]
    linarith only [v0 true,v0 false]
  have mixed : A X Y=(a*q)*k := score_mixed h3 ha u v
  have s : A Y X=A X Y := kernelForm_symm_of ν _ score_symm Y X
  have total : (B (coreCross false) z z+B (coreCross true) z z+a^2*kernelForm pairLaw pairLaw pairScoreK v v)/3+
      2*(a*q)*k-2/3*pairCost p*(nrm pairLaw v)^2≤A (X+Y) (X+Y) := by
    simp only [map_add,LinearMap.add_apply,s,mixed]
    linarith only [b,c]
  unfold linearKernel
  simp only [Layer.kernelForm_add_kernel,kernelForm_smul,soft_P h3 ha u v hu hv]
  have scaled := mul_le_mul_of_nonneg_left total (show 0≤2*t by positivity)
  change 2*a*(τ+2*t*(1/(p:ℝ))*(1/Real.sqrt p)+t^2*PairMeans.sigma p)*k+
    (2*t/3)*(B (coreCross false) z z+B (coreCross true) z z+a^2*kernelForm pairLaw pairLaw pairScoreK v v)-
    (4*t/3)*pairCost p*(nrm pairLaw v)^2 ≤ (τ+t^2*PairMeans.sigma p)*(2*a*k)+2*t*A (X+Y) (X+Y)
  dsimp only [q] at scaled
  linarith only [scaled]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
