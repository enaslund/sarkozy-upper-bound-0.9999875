module

public import Supplement.SelectedMiddleL20TiltSquarePairResidual
public import Supplement.SelectedMiddleL20TiltLinearRow
public import Sarkozy.Cuts.NormSums

/-! Compression of the centered square error to both protected
summands of the independent chamber. Private placements are positive.
The two crossed core placements factor through ordered-pair projections. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairSquare
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PositiveRoots
open Protected.PrivatePin (fullLaw)
open Protected.Features WeightedRectangle
variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def weight (p : ℕ) (z : ℝ) := z^2-PairMeans.sigma p
noncomputable def supMass (p : ℕ) := 1+23*(Real.sqrt p)⁻¹

theorem pair_marginal (h3 : p%4=3) (side : Bool) :
    coreLaw.map (CoreFibre.corePair (p:=p) side)=pairLaw := by
  apply Sarkozy.PartVLaws.law_eq_of_expect; intro h
  rw [FiniteLaw.expect_map]; exact PairTransform.projected h3 side h

theorem pulled (h3 : p%4=3) (four : Target.FourCycle) (side : Bool) (f g : CoreT (ZMod p)→ℝ) :
    |kernelForm coreLaw coreLaw (fun C D=>residual (CoreFibre.corePair side C) (CoreFibre.corePair (!side) D)) f g|≤
      price p*nrm coreLaw f*nrm coreLaw g := by
  apply (projection_norm_iff _ _ _ _ _).1 _ f g
  rw [pair_marginal h3,pair_marginal h3]; exact bilinear h3 four

theorem core_simple (side : Bool) (f : CoreT (ZMod p)→ℝ) (g : PairT (ZMod p)→ℝ) :
    let u := fun C=>f C*recOp pairLaw Rk g C
    kernelForm (fullLaw p) (fullLaw p) (coreKernel (weight p) side) (simple f g) (simple f g)=
      kernelForm coreLaw coreLaw (fun C D=>residual (CoreFibre.corePair side C) (CoreFibre.corePair (!side) D)) u u := by
  intro u
  let K (C D : CoreT (ZMod p)) := residual (CoreFibre.corePair side C) (CoreFibre.corePair (!side) D)
  refine (core_factor coreLaw pairLaw Rk K f f g g).trans ?_
  rw [kernelForm_apply]
  refine coreLaw.expect_congr (fun C=>?_); rw [←FiniteLaw.expect_const_mul]
  apply coreLaw.expect_congr; intro D; change _=u C*(K C D*u D); dsimp only [u]; ring

theorem private_simple (h3 : p%4=3) (four : Target.FourCycle) (f : CoreT (ZMod p)→ℝ) (g : PairT (ZMod p)→ℝ) :
    0≤kernelForm (fullLaw p) (fullLaw p) (privateKernel (weight p)) (simple f g) (simple f g) := by
  let u (a : PairT (ZMod p)) := g a*recAdj coreLaw Rk f a
  have he : kernelForm (fullLaw p) (fullLaw p) (privateKernel (weight p)) (simple f g) (simple f g)=
      kernelForm pairLaw pairLaw residual u u := by
    refine (private_factor coreLaw pairLaw Rk residual f f g g).trans ?_
    rw [kernelForm_apply]; apply pairLaw.expect_congr; intro a
    rw [←FiniteLaw.expect_const_mul]; apply pairLaw.expect_congr; intro b; dsimp only [u]; ring
  rw [he]; exact (core h3 four u).1

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem core_lift_eq (u : CoreT (ZMod p)→ℝ) : coreLift u=simple u (fun _=>1) := by
  funext x; simp only [simple,coreLift,mul_one]

theorem pair_lift_eq (v : PairT (ZMod p)→ℝ) : pairLift v=simple Schur.unitCore v := rfl

theorem core_cost (hp : 2^30≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : Target.FourCycle)
    (side : Bool) (f : CoreT (ZMod p)→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) (coreKernel (weight p) side) (coreLift f) (coreLift f)| ≤
      (price p*(supMass p)^2)*nrm coreLaw f^2 := by
  let a := fun C : CoreT (ZMod p)=>f C*recOp pairLaw Rk (fun _=>1) C
  have ua : nrm coreLaw a ≤ supMass p*nrm coreLaw f := by
    rw [show a=fun C=>rmass C*f C from funext (fun C=>by dsimp only [a];rw [rec_one,mul_comm])]
    exact nrm_mul_le _ _ _ (by unfold supMass; positivity) (PairTransform.rowMass_abs hp h3 w)
  rw [core_lift_eq,core_simple]
  apply (pulled h3 four side a a).trans
  have h := pow_le_pow_left₀ (nrm_nonneg _ _) ua 2
  nlinarith only [mul_le_mul_of_nonneg_left h (price_nonnegative (p:=p))]

theorem pair_cost (hp : 2^30≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : Target.FourCycle)
    (side : Bool) (hA : 0<aNorm p) {c : ℝ} (hc : Schur.RectangleBound p c) (v : PairT (ZMod p)→ℝ) (hv : pairLaw.expect v=0) :
    |kernelForm (fullLaw p) (fullLaw p) (coreKernel (weight p) side) (pairLift v) (pairLift v)| ≤
      (price p*(supMass p/aNorm p*c)^2)*nrm pairLaw v^2 := by
  let m := supMass p/aNorm p
  let y := recOp pairLaw Rc v
  have eq (C : CoreT (ZMod p)) : recOp pairLaw Rk v C=y C := by
    rw [recOp_Rk_split,hv,mul_zero,add_zero,show center pairLaw v=v from funext (fun b=>by simp [center,hv])]
  have u (C : CoreT (ZMod p)) : |Schur.unitCore C| ≤ m := by
    rw [Schur.unitCore,abs_div,abs_of_pos hA]
    exact div_le_div_of_nonneg_right (PairTransform.rowMass_abs hp h3 w C) hA.le
  have m0 : 0≤ m := by unfold m supMass; positivity
  have h1 := (nrm_mul_le coreLaw Schur.unitCore y m0 u).trans (mul_le_mul_of_nonneg_left (hc v) m0)
  have nu : 0≤nrm coreLaw (fun C=>Schur.unitCore C*y C) := nrm_nonneg _ _
  rw [pair_lift_eq,core_simple]
  simp only [eq]
  apply (pulled h3 four side _ _).trans
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nu h1 2) (price_nonnegative (p:=p))
  dsimp only [m] at h2; nlinarith only [h2]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairSquare
