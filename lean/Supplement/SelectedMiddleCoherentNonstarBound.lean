module

public import Supplement.SelectedMiddleCoherentNonstarIdentity

/-! The independent eight-edge rectangle estimate bounds the full
sixteen-edge nonstar remainder by 680/p on the actual half law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Sarkozy.PositiveRoots.CoherentFrame
open Sarkozy.SpectralC (rp)
open Sarkozy.SpectralD (rp_sq rp_nonneg)

private theorem one_arm {X Y : Type*} [Fintype X] [Fintype Y]
    (α : FiniteLaw X) (β : FiniteLaw Y) (K : X→Y→ℝ) {δ : ℝ} (hδ : 0≤δ)
    (hK : ∀ f, nrm α (recOp β K f)≤δ*nrm β f) (f : X×Y→ℝ) :
    |kernelForm (α.product β) (α.product β) (fun x y => K x.1 y.2) f f| ≤ δ*nrm (α.product β) f^2 := by
  let ν := α.product β
  let m := fun y => α.expect (fun x => f (x,y))
  have hm : nrm β m ≤ nrm ν f := by
    apply le_of_sq_le_sq _ (nrm_nonneg _ _)
    rw [nrm_sq_expect,nrm_sq_expect,FiniteLaw.expect_product,Cuts.expect_comm]
    exact β.expect_mono (fun y => α.mean_sq_le_second_moment (fun x => f (x,y)))
  have act (x : X×Y) : ν.expect (fun y => K x.1 y.2*f y)=recOp β K m x.1 := by
    dsimp only [ν]; rw [FiniteLaw.expect_product,Cuts.expect_comm]
    exact β.expect_congr fun y => α.expect_const_mul (K x.1 y) (fun a => f (a,y))
  have hn : nrm ν (fun x => recOp β K m x.1)=nrm α (recOp β K m) := by
    unfold nrm ip; rw [FiniteLaw.expect_product]; simp only [FiniteLaw.expect_const]
  rw [kernelForm_apply]
  change |ν.expect (fun x => f x*ν.expect (fun y => K x.1 y.2*f y))| ≤ _
  simp_rw [act]
  apply (abs_ip_le ν f (fun x => recOp β K m x.1)).trans
  rw [hn]
  exact (mul_le_mul_of_nonneg_left ((hK _).trans (mul_le_mul_of_nonneg_left hm hδ)) (nrm_nonneg _ _)).trans_eq (by ring)

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem rectangle_sub_one (hp : 2^40 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (g : PairT (ZMod p)→ℝ) :
    nrm coreLaw (recOp pairLaw (fun C b => Rk C b-1) g) ≤ ((52/5)*rp p)*nrm pairLaw g := by
  let a := fun C : CoreT (ZMod p) => rmass C-1
  let β := pairLaw (F:=ZMod p)
  have eq : recOp β (fun C b => Rk C b-1) g=fun C => recOp β Rc g C+β.expect g*a C := by
    funext C; unfold recOp
    have e (b : PairT (ZMod p)) : (Rk C b-1)*g b=Rc C b*g b+a C*g b := by dsimp [Rc,a]; ring
    rw [β.expect_congr e,FiniteLaw.expect_add,FiniteLaw.expect_const_mul,mul_comm (a C)]
  rw [eq]
  apply (nrm_add_le _ _ _).trans
  rw [nrm_smul]
  have hm := mul_le_mul (Cuts.abs_expect_le_nrm β g) (rectangle_mass_variation_small_40 w ao h3 hp)
    (nrm_nonneg coreLaw a) (nrm_nonneg β g)
  have hc := rectangle_centered_norm_small_40 w four h3 hp g
  apply (add_le_add hc hm).trans_eq
  dsimp only [β]
  ring

theorem nonstar_product (hp : 2^40 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (f : Full p→ℝ) :
    let ν := (coreLaw (F:=ZMod p)).product (pairLaw (F:=ZMod p))
    |kernelForm ν ν nonstar f f| ≤ (673*(p:ℝ)⁻¹)*nrm ν f^2 := by
  let ν := (coreLaw (F:=ZMod p)).product (pairLaw (F:=ZMod p))
  let A := fun (x y : Full p) => Nrect x.1 y.2
  let D := fun (C : CoreT (ZMod p)) (b : PairT (ZMod p)) => Rk C b-1
  let S := fun (x y : Full p) => D x.1 y.2*D y.1 x.2
  have e : (nonstar (F:=ZMod p))=fun x y => 1*A x y+1*A y x+1*S x y := by
    funext x y; rw [nonstar_rectangles (JointRows.PaleyGauss.chi_neg_one h3)]; simp only [one_mul]; rfl
  have hn := one_arm (coreLaw (F:=ZMod p)) pairLaw Nrect (by positivity) (rectangle_nonstar_norm_282_target w four h3 hp) f
  have hs := nrm_swapOp_le coreLaw pairLaw D (show 0 ≤ 52/5*rp p by positivity [rp_nonneg (p:=p)])
    (rectangle_sub_one hp h3 w ao four) f
  have hS : |kernelForm ν ν S f f| ≤ ((52/5)*rp p)^2*nrm ν f^2 := by
    rw [kernelForm_apply]
    change |ip ν f (swapOp coreLaw pairLaw D f)| ≤ _
    apply (abs_ip_le ν f (swapOp coreLaw pairLaw D f)).trans
    exact (mul_le_mul_of_nonneg_left hs (nrm_nonneg _ _)).trans_eq (by ring)
  dsimp only
  rw [e,kernelForm_add3,one_mul,one_mul,one_mul,kernelForm_transpose ν ν A f f]
  apply ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
  apply (add_le_add (add_le_add hn hn) hS).trans
  rw [mul_pow,rp_sq]
  have n : 0≤(p:ℝ)⁻¹*nrm ν f^2 := by positivity
  change _ ≤ _*nrm ν f^2
  linarith only [n]

theorem nonstar_actual (hp : 2^40 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (h6 : 6 ≤ Fintype.card (ZMod p)) (f : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) nonstar f f| ≤ (680*(p:ℝ)⁻¹)*nrm (halfLaw h6) f^2 := by
  have b := condLaw_abs (coreLaw.product pairLaw) Avoid (hP_pos h6) nonstar (nonstar_product hp h3 w ao four) f
  apply b.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [div_eq_mul_inv]
  have c := (hP_inv_le_privateCompression (by omega : 6≤p)).trans (privateCompression_le (by omega))
  have h := mul_le_mul_of_nonneg_left c (show 0 ≤ 673*(p:ℝ)⁻¹ by positivity)
  linarith only [h,show 0≤(p:ℝ)⁻¹ by positivity]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
