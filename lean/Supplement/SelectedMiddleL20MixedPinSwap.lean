module

public import Supplement.SelectedMiddleL20PinSwap
public import Sarkozy.PositiveRoots.Layer

/-! Swapped rectangle estimates when the two core coordinates condition
the two halves on different laws. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected
open Sarkozy.Cuts Sarkozy.Recentering

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem mixed_form (α γ : FiniteLaw X) (β : FiniteLaw Y) (K L : X→Y→ℝ) {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hK : ∀ u,nrm α (recOp β K u)≤a*nrm β u)
    (hL : ∀ u,nrm γ (recOp β L u)≤b*nrm β u) (f g : X×Y→ℝ) :
    |kernelForm (α.product β) (γ.product β) (fun x y => K x.1 y.2*L y.1 x.2) f g|≤
      (a*b)*nrm (α.product β) f*nrm (γ.product β) g := by
  let R := fun (y : Y) x => L x y
  let G := fun z : Y×X => g (z.2,z.1)
  let T := tensOp β γ K R G
  have hG : nrm (β.product γ) G=nrm (γ.product β) g := PositiveRoots.nrm_prodComm _ _ _
  have hV (u v : Y→ℝ) : |ip α (recOp β K u) (recOp β K v)|≤ a^2*nrm β u*nrm β v := by
    exact (abs_ip_le _ _ _).trans ((mul_le_mul (hK u) (hK v) (nrm_nonneg _ _) (mul_nonneg ha (nrm_nonneg _ _))).trans_eq (by ring))
  have hW (u v : X→ℝ) : |ip β (recOp γ R u) (recOp γ R v)|≤ b^2*nrm γ u*nrm γ v := by
    have h := nrm_recAdj_le γ β L hb hL
    exact (abs_ip_le _ _ _).trans ((mul_le_mul (h u) (h v) (nrm_nonneg _ _) (mul_nonneg hb (nrm_nonneg _ _))).trans_eq (by ring))
  have hh := frame_tensor α β β β γ γ K K R R (sq_nonneg a) (sq_nonneg b) hV hW G G
  change |ip (α.product β) T T|≤ a^2*b^2*nrm (β.product γ) G*nrm (β.product γ) G at hh
  rw [←nrm_sq_eq,abs_of_nonneg (sq_nonneg _),hG] at hh
  have hT : nrm (α.product β) T≤(a*b)*nrm (γ.product β) g :=
    le_of_sq_le_sq (hh.trans_eq (by ring)) (mul_nonneg (mul_nonneg ha hb) (nrm_nonneg _ _))
  have eq (x : X×Y) : (γ.product β).expect (fun y => K x.1 y.2*L y.1 x.2*g y)=T x := by
    unfold T tensOp G R
    rw [FiniteLaw.expect_product,FiniteLaw.expect_product,Cuts.expect_comm]
  rw [kernelForm_apply]; simp_rw [eq]
  exact (abs_ip_le (α.product β) f T).trans ((mul_le_mul_of_nonneg_left hT (nrm_nonneg _ _)).trans_eq (by ring))

private theorem unit_bound (α : FiniteLaw X) (β : FiniteLaw Y) (h : Y→ℝ) :
    nrm α (recOp β (fun _ _ => 1) h)≤1*nrm β h := by
  rw [one_mul]; apply le_of_sq_le_sq _ (nrm_nonneg _ _)
  simp only [nrm_sq_expect,recOp,one_mul,FiniteLaw.expect_const]
  exact β.mean_sq_le_second_moment _

theorem mixed_swapped_error (α γ : FiniteLaw X) (β : FiniteLaw Y) (K L : X→Y→ℝ) {δ : ℝ}
    (hδ : 0≤δ) (hK : ∀ u,nrm α (recOp β K u)≤δ*nrm β u)
    (hL : ∀ u,nrm γ (recOp β L u)≤δ*nrm β u) (f g : X×Y→ℝ) :
    |kernelForm (α.product β) (γ.product β) (fun x y => (1+K x.1 y.2)*(1+L y.1 x.2)-1) f g|≤
      (2*δ+δ^2)*nrm (α.product β) f*nrm (γ.product β) g := by
  let A := fun x y : X×Y => K x.1 y.2
  let B := fun x y : X×Y => L y.1 x.2
  let P := fun x y : X×Y => K x.1 y.2*L y.1 x.2
  have hA := mixed_form α γ β K (fun _ _ => 1) hδ zero_le_one hK (unit_bound γ β) f g
  have hB := mixed_form α γ β (fun _ _ => 1) L zero_le_one hδ (unit_bound α β) hL f g
  simp only [mul_one,one_mul] at hA hB
  have hP := mixed_form α γ β K L hδ hδ hK hL f g
  have eq (x y : X×Y) : (1+K x.1 y.2)*(1+L y.1 x.2)-1=A x y+B x y+P x y := by dsimp [A,B,P]; ring
  simp_rw [eq]
  rw [PositiveRoots.Layer.kernelForm_add_kernel _ _ _ P,PositiveRoots.Layer.kernelForm_add_kernel _ _ A B]
  apply (abs_add_le _ _).trans
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add hA hB)) hP).trans_eq (by ring)

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected
