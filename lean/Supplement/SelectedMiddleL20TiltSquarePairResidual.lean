module

public import Supplement.SelectedMiddleL20TiltMassBlock
public import Supplement.SelectedMiddleCoherentPhysicalLinear

/-! The squared pair score after removing its exact constant mode is
positive and has operator norm at most q (4/(1-q)+2q) on ordered pairs. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairSquare
open Finset Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.Recentering
variable {p : ℕ} [Fact p.Prime] [Nonempty (PairT (ZMod p))]

noncomputable def residual (a b : PairT (ZMod p)) := pairScore a.val b.val^2-PairMeans.sigma p
noncomputable def price (p : ℕ) := (4/(1-1/(p:ℝ))+2*(1/(p:ℝ)))*(1/(p:ℝ))

omit [Nonempty (PairT (ZMod p))] in
theorem price_nonnegative : 0≤price p := by
  have pp : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have q : 1/(p:ℝ)<1 := by rw [div_lt_one (by linarith : (0:ℝ)<p)]; exact pp
  unfold price; positivity

omit [Nonempty (PairT (ZMod p))] in
theorem symm (a b : PairT (ZMod p)) : residual a b=residual b a := by unfold residual; rw [pairScore_comm]

theorem row (h3 : p%4=3) (a : PairT (ZMod p)) : pairLaw.expect (residual a)=0 := by
  let ν := pairLaw (F:=ZMod p)
  change ν.expect (fun b=>pairScore a.val b.val^2-PairMeans.sigma p)=0
  rw [FiniteLaw.expect_sub,FiniteLaw.expect_const,PairMeans.ordered h3 (fun z=>z^2), (PairMeans.moments (p:=p) (by omega)).2,sub_self]

theorem form_center (h3 : p%4=3) (f g : PairT (ZMod p)→ℝ) :
    kernelForm pairLaw pairLaw residual (center pairLaw f) (center pairLaw g)=kernelForm pairLaw pairLaw residual f g := by
  let ν := pairLaw (F:=ZMod p)
  let A := kernelForm ν ν (residual (p:=p))
  let one : PairT (ZMod p)→ℝ := fun _=>1
  have right (v : PairT (ZMod p)→ℝ) : A v one=0 := by
    rw [show A v one=_ from kernelForm_apply ν ν residual v one]
    simp only [one,mul_one]
    change ν.expect (fun x=>v x*pairLaw.expect (residual x))=0
    simp only [row h3,mul_zero,FiniteLaw.expect_const]
  have left (v : PairT (ZMod p)→ℝ) : A one v=0 := (kernelForm_symm_of ν _ symm one v).trans (right v)
  have cen (v : PairT (ZMod p)→ℝ) : center ν v=v-(ν.expect v) • one := by funext b; simp only [center,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,one,mul_one]
  change A (center ν f) (center ν g)=A f g
  rw [cen,cen]
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,left,right,mul_zero,sub_zero]

private theorem gram_identity {X Z : Type*} [Fintype X] [Fintype Z] (ν : FiniteLaw X) (π : FiniteLaw Z)
    (k : X→Z→ℝ) (f : X→ℝ) : kernelForm ν ν (fun x y=>ip π (k x) (k y)) f f=nrm π (recAdj ν k f)^2 := by
  rw [nrm_sq_eq,kernelForm_apply]
  exact (ip_recOp_recOp π ν ν (fun z x=>k x z) (fun z x=>k x z) f f).symm

theorem core (h3 : p%4=3) (four : Target.FourCycle) (f : PairT (ZMod p)→ℝ) :
    0≤kernelForm pairLaw pairLaw residual f f ∧
      kernelForm pairLaw pairLaw residual f f≤price p*nrm pairLaw f^2 := by
  let ν := pairLaw (F:=ZMod p)
  let π := FiniteLaw.uniform (ZMod p×ZMod p)
  let k (a : PairT (ZMod p)) := rhoV a.val
  let G (a b : PairT (ZMod p)) := ip π (k a) (k b)
  let h := center ν f
  let c := (1-2/(p:ℝ))^2-PairMeans.sigma p
  have e (a b : PairT (ZMod p)) : residual a b=(p:ℝ)*G a b+c := by
    have x := pairScore_sq_sub a.property b.property
    rw [ZMod.card] at x; dsimp only [residual,c,G,k,π]; linarith
  have E : kernelForm ν ν residual f f=(p:ℝ)*kernelForm ν ν G h h := by
    rw [←form_center h3]
    change kernelForm ν ν residual h h=_
    rw [show residual (p:=p)=fun a b=>(p:ℝ)*G a b+c*(1:ℝ) from funext (fun a=>funext (fun b=>by rw [mul_one];exact e a b)),
      Layer.kernelForm_add_kernel,kernelForm_smul,kernelForm_smul,Layer.kernelForm_const_one]
    have z : ν.expect h=0 := expect_center _ _
    simp [z]
  rw [E]
  have nonneg : 0≤kernelForm ν ν G h h := by rw [gram_identity]; positivity
  have ub := pair_residual_gram four (p:=p) (by omega) h
  have q : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have eq : (p:ℝ)*((4/(1-1/(p:ℝ))+2*(1/(p:ℝ)))*(1/(p:ℝ))^2)=price p := by
    unfold price; field_simp
  have hn := pow_le_pow_left₀ (nrm_nonneg _ _) (nrm_center_le ν f) 2
  refine ⟨mul_nonneg q.le nonneg,?_⟩
  calc _ ≤ (p:ℝ)*((4/(1-1/(p:ℝ))+2*(1/(p:ℝ)))*(1/(p:ℝ))^2*nrm ν h^2) := mul_le_mul_of_nonneg_left ub q.le
       _ ≤ _ := by rw [←mul_assoc,eq]; exact mul_le_mul_of_nonneg_left hn price_nonnegative

theorem bilinear (h3 : p%4=3) (four : Target.FourCycle) (f g : PairT (ZMod p)→ℝ) :
    |kernelForm pairLaw pairLaw residual f g|≤price p*nrm pairLaw f*nrm pairLaw g := by
  exact Coherent.bilinear _ _ symm (fun v=>by rw [abs_of_nonneg (core h3 four v).1]; exact (core h3 four v).2) f g

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairSquare
