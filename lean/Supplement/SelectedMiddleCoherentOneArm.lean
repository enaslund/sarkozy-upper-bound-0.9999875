module

public import Supplement.SelectedMiddleCoherentRawStars
public import Supplement.SelectedMiddleCoherentNonstarInteraction

/-! A single rectangle arm leaves one free private transform and one free
core transform, both acting on the same trace label. Cauchy–Schwarz is
applied after taking the signed integral on each free fibre. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots

section Abstract
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

theorem arm_form (α : FiniteLaw X) (β : FiniteLaw Y) (K : X→Y→ℝ) (f g : X×Y→ℝ) :
    kernelForm (α.product β) (α.product β) (fun x y => K x.1 y.2) f g =
      kernelForm α β K (fun x => β.expect (fun y => f (x,y))) (fun y => α.expect (fun x => g (x,y))) := by
  simp only [kernelForm_apply,FiniteLaw.expect_product]
  apply α.expect_congr; intro x
  rw [←β.expect_mul_const]
  apply β.expect_congr; intro y
  rw [expect_comm α β]
  simp only [FiniteLaw.expect_const_mul]

theorem fibre_bound (α : FiniteLaw X) (β : FiniteLaw Y) (π : FiniteLaw Z)
    (U : X→Z→ℝ) (V : Y→Z→ℝ) (hU : ∀ x z, |U x z| ≤ 1) {c : ℝ} (hc : 0≤c)
    (hV : ∀ F,nrm β (recOp π V F)≤c*nrm π F) (f : X×Y→ℝ) :
    nrm π (fun z => nrm α (fun x => U x z*recAdj β V (fun y => f (x,y)) z)) ≤ c*nrm (α.product β) f := by
  apply nrm_le_of_sq_le _ _ hc
  simp only [nrm_sq_expect,FiniteLaw.expect_product]
  rw [expect_comm π α,←α.expect_const_mul]
  apply α.expect_mono; intro x
  have b := pow_le_pow_left₀ (nrm_nonneg _ _) (nrm_recAdj_le β π V hc hV (fun y => f (x,y))) 2
  rw [mul_pow,nrm_sq_expect,nrm_sq_expect] at b
  apply LE.le.trans _ b
  apply π.expect_mono; intro z
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (hU x z))

theorem arm_modulation (α : FiniteLaw X) (β : FiniteLaw Y) (π : FiniteLaw Z) (K : X→Y→ℝ)
    (U U' : X→Z→ℝ) (V V' : Y→Z→ℝ) (hU : ∀ x z, |U x z| ≤ 1) (hV' : ∀ y z, |V' y z| ≤ 1)
    {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hK : ∀ G,nrm α (recOp β K G) ≤ a*nrm β G)
    (hU' : ∀ G,nrm α (recOp π U' G) ≤ b*nrm π G)
    (hV : ∀ G,nrm β (recOp π V G) ≤ c*nrm π G)
    (f g : X×Y→ℝ) :
    |kernelForm (α.product β) (α.product β) (fun x y => K x.1 y.2*
      ip π (fun z => U x.1 z*V x.2 z) (fun z => U' y.1 z*V' y.2 z)) f g| ≤
      (a*b*c)*nrm (α.product β) f*nrm (α.product β) g := by
  let L := fun z x => U x z*recAdj β V (fun y => f (x,y)) z
  let R := fun z y => V' y z*recAdj α U' (fun x => g (x,y)) z
  have hl := fibre_bound α β π U V hU hc hV f
  have hr := fibre_bound β α π V' U' hV' hb hU' (fun w => g (w.2,w.1))
  rw [nrm_prodComm] at hr
  rw [modulation_form]; apply (π.abs_expect_le _).trans
  have bound (z : Z) :
      |kernelForm (α.product β) (α.product β) (fun x y => K x.1 y.2)
        (fun x => (U x.1 z*V x.2 z)*f x) (fun y => (U' y.1 z*V' y.2 z)*g y)| ≤
        a*(nrm α (L z)*nrm β (R z)) := by
    rw [arm_form]
    have e (x : X) : β.expect (fun y => (U x z*V y z)*f (x,y))=L z x := by
      simp only [L,recAdj,mul_assoc,FiniteLaw.expect_const_mul]
    have e' (y : Y) : α.expect (fun x => (U' x z*V' y z)*g (x,y))=R z y := by
      simp only [R,recAdj,mul_comm (U' _ _) (V' _ _),mul_assoc,FiniteLaw.expect_const_mul]
    simp_rw [e,e',kernelForm_apply]
    change |ip α (L z) (recOp β K (R z))| ≤ _
    apply (abs_ip_le _ _ _).trans
    exact (mul_le_mul_of_nonneg_left (hK _) (nrm_nonneg _ _)).trans_eq (by ring)
  apply (π.expect_mono bound).trans
  rw [FiniteLaw.expect_const_mul]
  have cs := (le_abs_self (ip π (fun z => nrm α (L z)) (fun z => nrm β (R z)))).trans (abs_ip_le π _ _)
  apply (mul_le_mul_of_nonneg_left cs ha).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hl hr (nrm_nonneg _ _) (mul_nonneg hc (nrm_nonneg _ _))) ha).trans_eq
  ring

end Abstract
end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
