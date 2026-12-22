module

public import Supplement.SelectedMiddleL20TiltLinearChamber
public import Sarkozy.PositiveRoots.CoherentRectangleExpansion

/-! Compressing the three linear score placements to the two protected
summands. The retained terms act only on the core law and the ordered-pair
law; the private placement is positive. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PositiveRoots
open Sarkozy.SpectralC.TwoLabel
open Protected.PrivatePin (fullLaw)
open Protected.Features Protected.Features.Schur WeightedRectangle

variable {p : ℕ} [Fact p.Prime] [Nonempty (PairT (ZMod p))]

noncomputable def pairScoreK (a b : PairT (ZMod p)) := pairScore a.val b.val

theorem score_gram (f : PairT (ZMod p)→ℝ) : kernelForm pairLaw pairLaw pairScoreK f f=
    Real.sqrt (p:ℝ)*nrm (fieldLaw p) (recAdj pairLaw PairTransform.kernel f)^2 := by
  have e : pairScoreK (p:=p)=fun a b=>Real.sqrt (p:ℝ)*ip (fieldLaw p) (PairTransform.kernel a) (PairTransform.kernel b) :=
    funext (fun a=>funext (PairTransform.score_ip a))
  rw [e,kernelForm_smul,nrm_sq_eq,kernelForm_apply]
  exact congrArg (Real.sqrt (p:ℝ)*·)
    (ip_recOp_recOp (fieldLaw p) pairLaw pairLaw (fun z a=>PairTransform.kernel a z) _ f f).symm

theorem pair_score_bound (hp : 3≤p) (f g : PairT (ZMod p)→ℝ) :
    |kernelForm pairLaw pairLaw pairScoreK f g|≤(Real.sqrt (p:ℝ))⁻¹*nrm pairLaw f*nrm pairLaw g := by
  let r := (Real.sqrt (p:ℝ))⁻¹
  let π := fieldLaw p
  let μ := pairLaw (F:=ZMod p)
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have sr := Real.sqrt_pos.mpr pp
  have q : (p:ℝ)⁻¹=r^2 := by unfold r;rw [inv_pow,Real.sq_sqrt pp.le]
  have nr (F : ZMod p→ℝ) : nrm μ (recOp π PairTransform.kernel F)≤r*nrm π F := by
    apply le_of_sq_le_sq _ (mul_nonneg (inv_pos.mpr sr).le (nrm_nonneg _ _))
    rw [mul_pow,←q,nrm_sq_expect]
    exact PairTransform.kernel_map hp F
  have na := nrm_recAdj_le μ π PairTransform.kernel (inv_pos.mpr sr).le nr
  apply Coherent.bilinear μ _ (fun x y=>pairScore_comm _ _) _ f g
  intro v
  change |kernelForm pairLaw pairLaw pairScoreK v v| ≤ _
  rw [score_gram,abs_of_nonneg (mul_nonneg sr.le (sq_nonneg _))]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nrm_nonneg _ _) (na v) 2) sr.le
  apply h.trans_eq
  change Real.sqrt (p:ℝ)*(r*nrm μ v)^2=r*nrm μ v^2
  unfold r;field_simp

variable [Nonempty (CoreT (ZMod p))]

noncomputable def coreCross (side : Bool) (C D : CoreT (ZMod p)) :=
  pairScoreK (CoreFibre.corePair side C) (CoreFibre.corePair (!side) D)

theorem cross_norm (hp : 3≤p) (h3 : p%4=3) (side : Bool) (u v : CoreT (ZMod p)→ℝ) :
    |kernelForm coreLaw coreLaw (coreCross side) u v|≤(Real.sqrt (p:ℝ))⁻¹*nrm coreLaw u*nrm coreLaw v := by
  apply (projection_norm_iff coreLaw (CoreFibre.corePair side) (CoreFibre.corePair (!side)) pairScoreK _).1 _ u v
  rw [PairSquare.pair_marginal h3,PairSquare.pair_marginal h3]
  exact pair_score_bound hp

theorem core_score_form (side : Bool) (f : CoreT (ZMod p)→ℝ) (g : PairT (ZMod p)→ℝ) :
    let u := fun C=>f C*recOp pairLaw Rk g C
    kernelForm (fullLaw p) (fullLaw p) (coreKernel id side) (simple f g) (simple f g)=
      kernelForm coreLaw coreLaw (coreCross side) u u := by
  intro u
  refine (core_factor coreLaw pairLaw Rk (coreCross side) f f g g).trans ?_
  rw [kernelForm_apply]
  apply coreLaw.expect_congr;intro C;rw [←FiniteLaw.expect_const_mul]
  apply coreLaw.expect_congr;intro D;dsimp only [u];ring

theorem private_score_form (f : CoreT (ZMod p)→ℝ) (g : PairT (ZMod p)→ℝ) :
    let v := fun b=>g b*recAdj coreLaw Rk f b
    kernelForm (fullLaw p) (fullLaw p) (privateKernel id) (simple f g) (simple f g)=
      kernelForm pairLaw pairLaw pairScoreK v v := by
  intro v
  refine (private_factor coreLaw pairLaw Rk pairScoreK f f g g).trans ?_
  rw [kernelForm_apply]
  apply pairLaw.expect_congr;intro b;rw [←FiniteLaw.expect_const_mul]
  apply pairLaw.expect_congr;intro e;dsimp only [v];ring

theorem private_core_positive (u : CoreT (ZMod p)→ℝ) :
    0≤kernelForm (fullLaw p) (fullLaw p) (privateKernel id) (coreLift u) (coreLift u) := by
  rw [PairSquare.core_lift_eq,private_score_form,score_gram];positivity

theorem private_pair (h3 : p%4=3) (ha : aNorm p≠0) (v : PairT (ZMod p)→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) (privateKernel id) (pairLift v) (pairLift v)=
      aNorm p^2*kernelForm pairLaw pairLaw pairScoreK v v := by
  rw [PairSquare.pair_lift_eq,private_score_form]
  simp only [adj_unit h3 ha]
  have e : (fun b=>v b*aNorm p)=aNorm p • v := by funext b;simp only [Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [e];simp only [map_smul,LinearMap.smul_apply,smul_eq_mul];ring

theorem core_core (side : Bool) (u : CoreT (ZMod p)→ℝ) :
    let z := fun C=>u C*rmass C
    kernelForm (fullLaw p) (fullLaw p) (coreKernel id side) (coreLift u) (coreLift u)=
      kernelForm coreLaw coreLaw (coreCross side) z z := by
  rw [PairSquare.core_lift_eq,core_score_form];simp only [rec_one]

noncomputable def pairCost (p : ℕ) [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] :=
  (Real.sqrt (p:ℝ))⁻¹*(PairSquare.supMass p/aNorm p*rectPrice p)^2

theorem core_pair (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (four : Target.FourCycle)
    (side : Bool) (v : PairT (ZMod p)→ℝ) (hv : pairLaw.expect v=0) :
    |kernelForm (fullLaw p) (fullLaw p) (coreKernel id side) (pairLift v) (pairLift v)|≤
      pairCost p*(nrm pairLaw v)^2 := by
  let m := PairSquare.supMass p/aNorm p
  let y := recOp pairLaw Rc v
  let r := (Real.sqrt (p:ℝ))⁻¹
  have ha := (aMinus_pos (show 1024≤p by omega)).trans_le (aNorm_lower h3 (by omega) w)
  have e (C : CoreT (ZMod p)) : recOp pairLaw Rk v C=y C := by
    rw [recOp_Rk_split,hv,mul_zero,add_zero,show center pairLaw v=v from funext (fun b=>by simp [center,hv])]
  have h (C : CoreT (ZMod p)) : |Schur.unitCore C| ≤ m := by
    rw [unitCore,abs_div,abs_of_pos ha]
    exact div_le_div_of_nonneg_right (PairTransform.rowMass_abs hp h3 (weilBound_of_target w p (by omega)) C) ha.le
  have m0 : 0 ≤ m := by dsimp only [m,PairSquare.supMass];positivity
  have b := (nrm_mul_le coreLaw Schur.unitCore y m0 h).trans
    (mul_le_mul_of_nonneg_left (rectangle_bound (show 2^24≤p by omega) h3 w four v) m0)
  rw [PairSquare.pair_lift_eq,core_score_form];simp only [e]
  apply (cross_norm (by omega) h3 side _ _).trans
  have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nrm_nonneg _ _) b 2) (show 0≤r by dsimp only [r];positivity)
  dsimp only [pairCost,m,r] at *;nlinarith only [z]

theorem average_score (f g : Full p→ℝ) :
    let A := kernelForm (fullLaw p) (fullLaw p)
    A linearScore f g=(A (coreKernel id false) f g+A (privateKernel id) f g+A (coreKernel id true) f g)/3 := by
  dsimp only
  let V (i : Fin 3) (x y : Full p) := Ksoft x y*score i x y
  have e : linearScore (p:=p)=fun x y=>(1/3:ℝ)*(V 0 x y+V 1 x y+V 2 x y) := by
    funext x y;unfold linearScore etaBar;simp only [Fin.sum_univ_three,V];ring
  rw [e,kernelForm_smul,Layer.kernelForm_add_kernel,Layer.kernelForm_add_kernel]
  let z := kernelForm (fullLaw p) (fullLaw p) (V 0) f g+kernelForm (fullLaw p) (fullLaw p) (V 1) f g+
    kernelForm (fullLaw p) (fullLaw p) (V 2) f g
  change (1/3:ℝ)*z=z/3;ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
