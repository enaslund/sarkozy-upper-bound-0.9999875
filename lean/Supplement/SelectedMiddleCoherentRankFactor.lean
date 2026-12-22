module

public import Supplement.SelectedMiddleCoherentStarResidual
public import Supplement.SelectedMiddleCoherentRawZ
public import Supplement.SelectedMiddleCoherentRawW

/-! In a pure-core rank/star term one side of the form is a core marginal.
The zero full mean kills the constant output of the Z-product exceptional
term. The opposite side is the tensor product of two free transforms. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.L20Cap

section Abstract
variable {X Y Z T : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]

theorem tensor_norm (α : FiniteLaw X) (β : FiniteLaw Y) (π : FiniteLaw Z) (κ : FiniteLaw T)
    (U : X→Z→ℝ) (V : Y→T→ℝ) {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hU : ∀ F,nrm α (recOp π U F)≤a*nrm π F) (hV : ∀ F,nrm β (recOp κ V F)≤b*nrm κ F)
    (F : Z×T→ℝ) : nrm (α.product β) (tensOp π κ U V F) ≤ (a*b)*nrm (π.product κ) F := by
  have A (u v : Z→ℝ) : |ip α (recOp π U u) (recOp π U v)| ≤ a^2*nrm π u*nrm π v :=
    (abs_ip_le _ _ _).trans ((mul_le_mul (hU u) (hU v) (nrm_nonneg _ _) (mul_nonneg ha (nrm_nonneg _ _))).trans_eq (by ring))
  have B (u v : T→ℝ) : |ip β (recOp κ V u) (recOp κ V v)| ≤ b^2*nrm κ u*nrm κ v :=
    (abs_ip_le _ _ _).trans ((mul_le_mul (hV u) (hV v) (nrm_nonneg _ _) (mul_nonneg hb (nrm_nonneg _ _))).trans_eq (by ring))
  have H := frame_tensor α β π π κ κ U U V V (sq_nonneg a) (sq_nonneg b) A B F F
  rw [←nrm_sq_eq,abs_of_nonneg (sq_nonneg _)] at H
  exact le_of_sq_le_sq (H.trans_eq (by ring)) (mul_nonneg (mul_nonneg ha hb) (nrm_nonneg _ _))

theorem marginal_synth (α : FiniteLaw X) (β : FiniteLaw Y) (π : FiniteLaw Z)
    (U : X→Z→ℝ) (V : X×Y→Z→ℝ) (f g : X×Y→ℝ) :
    kernelForm (α.product β) (α.product β) (fun x y => ip π (U x.1) (V y)) f g =
      ip α (meanRight β f) (recOp π U (recAdj (α.product β) V g)) := by
  let ν := α.product β
  change kernelForm ν ν (fun x y => ip π (U x.1) (V y)) f g=_
  rw [kernelForm_apply]
  change ip ν f (recOp ν (fun x y => π.expect (fun z => U x.1 z*V y z)) g)=_
  rw [recOp_featureComposition ν π (fun x : X×Y => U x.1) V g]
  simp only [ip,ν,FiniteLaw.expect_product,recOp,FiniteLaw.expect_mul_const,meanRight]

theorem rankfactor_norm (α : FiniteLaw X) (β : FiniteLaw Y) (π : FiniteLaw Z) (κ : FiniteLaw T)
    (A : X→Z×T→ℝ) (U : X→Z→ℝ) (V : Y→T→ℝ) (e : (Z×T→ℝ)→ℝ)
    {c a b : ℝ} (hc : 0≤c) (ha : 0≤a) (hb : 0≤b)
    (hA : ∀ F,nrm α (fun x => recOp (π.product κ) A F x-e F)≤c*nrm (π.product κ) F)
    (hU : ∀ F,nrm α (recOp π U F) ≤ a*nrm π F) (hV : ∀ F,nrm β (recOp κ V F) ≤ b*nrm κ F)
    (f g : X×Y→ℝ) (hf : (α.product β).expect f=0) :
    |kernelForm (α.product β) (α.product β)
      (fun x y => ip (π.product κ) (A x.1) (fun z => U y.1 z.1*V y.2 z.2)) f g| ≤
      (c*a*b)*nrm (α.product β) f*nrm (α.product β) g := by
  let ν := α.product β
  let γ := π.product κ
  let B := fun (y : X×Y) (z : Z×T) => U y.1 z.1*V y.2 z.2
  let G := recAdj ν B g
  have Gnorm : nrm γ G≤(a*b)*nrm ν g := nrm_recAdj_le ν γ B (mul_nonneg ha hb)
    (tensor_norm α β π κ U V ha hb hU hV) g
  have m : α.expect (meanRight β f)=0 := by rw [FiniteLaw.expect_product] at hf; exact hf
  have n : nrm α (meanRight β f)≤nrm ν f := by
    apply le_of_sq_le_sq _ (nrm_nonneg _ _); rw [nrm_sq_expect,nrm_sq_expect,FiniteLaw.expect_product]; exact α.expect_mono (fun x => β.mean_sq_le_second_moment _)
  rw [marginal_synth]
  change |ip α (meanRight β f) (recOp γ A G)| ≤ _
  have eq : ip α (meanRight β f) (recOp γ A G)=ip α (meanRight β f) (fun x => recOp γ A G x-e G) := by
    simp only [ip,mul_sub,FiniteLaw.expect_sub,FiniteLaw.expect_mul_const,m,zero_mul,sub_zero]
  rw [eq]
  apply (abs_ip_le _ _ _).trans
  apply (mul_le_mul n ((hA _).trans (mul_le_mul_of_nonneg_left Gnorm hc)) (nrm_nonneg _ _) (nrm_nonneg _ _)).trans_eq
  ring

end Abstract
end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
