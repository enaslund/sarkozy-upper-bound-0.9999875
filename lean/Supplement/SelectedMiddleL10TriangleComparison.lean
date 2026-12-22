module

public import Supplement.SelectedMiddleL10TriangleLaw
public import Supplement.SelectedMiddleL10Positive

/-! Counting form of the independent triangle bound, with a compression
and a nonnegative symmetric deletion. -/
@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRoot.L10.Incidence
open Finset Sarkozy.Cuts Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev M (p : ℕ) [Fact p.Prime] : ℝ := (Fintype.card (Arc p):ℝ)*p

theorem M_pos : 0 < M p := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)

noncomputable def raw (x y : Obs p) : ℝ := K x.1 y.2 * K y.1 x.2 / M p

theorem K_nonnegative (e : Arc p) (a : ZMod p) : 0 ≤ K e a := by unfold K; split_ifs <;> positivity

theorem raw_nonnegative (x y : Obs p) : 0 ≤ raw x y := div_nonneg (mul_nonneg (K_nonnegative _ _) (K_nonnegative _ _)) M_pos.le

theorem raw_symm (x y : Obs p) : raw x y = raw y x := by unfold raw; rw [mul_comm (K _ _)]

theorem base_weight (x : Obs p) : ((arcLaw p).product (points p)).weight x = (M p)⁻¹ := by
  change (Fintype.card (Arc p):ℝ)⁻¹ * (Fintype.card (ZMod p):ℝ)⁻¹ = _
  rw [ZMod.card,mul_inv]

private theorem base_expect (f : Obs p → ℝ) :
    ((arcLaw p).product (points p)).expect f = (M p)⁻¹ * ∑ x,f x := by
  simp only [FiniteLaw.expect,base_weight,mul_sum]

private def exchange : (Obs p × Obs p) ≃ (Obs p × Obs p) where
  toFun x := ((x.1.1,x.2.2),(x.2.1,x.1.2))
  invFun x := ((x.1.1,x.2.2),(x.2.1,x.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem raw_row (h3 : p%4=3) (x : Obs p) : ∑ y,raw x y = 1 := by
  have hh := base_expect (fun y : Obs p => K x.1 y.2 * K y.1 x.2)
  rw [FiniteLaw.expect_product] at hh
  simp only [FiniteLaw.expect_mul_const,row_normalized h3,one_mul,column_normalized h3] at hh
  simpa only [raw,div_eq_mul_inv,sum_mul,mul_sum,mul_comm _ (M p)⁻¹] using hh.symm

theorem raw_lower (h3 : p%4=3) (f : Obs p → ℝ) :
    -Real.sqrt (3/(p:ℝ)) * ∑ x,f x^2 ≤ ∑ x,∑ y,f x*raw x y*f y := by
  have h := paired_lower h3 f
  rw [base_expect] at h
  have ex : ((joint h3).product (joint h3)).expect (fun x => f (x.1.1,x.2.2)*f (x.2.1,x.1.2)) =
      (M p)⁻¹ * ∑ x,∑ y, f x*raw x y*f y := by
    rw [← Fintype.sum_prod_type (f := fun xy : Obs p × Obs p => f xy.1*raw xy.1 xy.2*f xy.2),mul_sum]
    rw [← exchange.sum_comp]
    unfold FiniteLaw.expect
    refine sum_congr rfl fun x _ => ?_
    change (((((arcLaw p).product (points p)).weight x.1 * K x.1.1 x.1.2) *
      (((arcLaw p).product (points p)).weight x.2 * K x.2.1 x.2.2)) * _) = _
    rw [base_weight,base_weight]
    change _ = (M p)⁻¹*(f (x.1.1,x.2.2)*(K x.1.1 x.1.2*K x.2.1 x.2.2/M p)*f (x.2.1,x.1.2))
    ring
  rw [ex] at h
  exact le_of_mul_le_mul_left (by nlinarith only [h] : (M p)⁻¹ * _ ≤ (M p)⁻¹ * _) (inv_pos.mpr M_pos)

section Compression
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

private def extendZero (ι : X ↪ Y) (f : X → ℝ) (y : Y) := ∑ x,if y=ι x then f x else 0

omit [Fintype Y] in
private theorem restrict_extend (ι : X ↪ Y) (f : X → ℝ) (x : X) : extendZero ι f (ι x) = f x := by
  simp [extendZero,ι.injective.eq_iff]

omit [DecidableEq X] in
private theorem extend_dot (ι : X ↪ Y) (f : X → ℝ) (g : Y → ℝ) :
    ∑ y,extendZero ι f y*g y = ∑ x,f x*g (ι x) := by
  simp only [extendZero,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem compression_deletion (ι : X ↪ Y) (R : Y → Y → ℝ) (A : X → X → ℝ)
    {s t d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) (hr : ∀ x y, 0 ≤ R x y)
    (hsym : ∀ x y, t*R (ι x) (ι y)-A x y = t*R (ι y) (ι x)-A y x)
    (hdom : ∀ x y,A x y ≤ t*R (ι x) (ι y)) (hrow : ∀ x,∑ y,R x y ≤ 1)
    (harow : ∀ x,t-d ≤ ∑ y,A x y)
    (hlo : ∀ g : Y → ℝ, -s*(∑ y,g y^2) ≤ ∑ y,∑ z,g y*R y z*g z)
    (f : X → ℝ) :
    -(t*s+d) * ∑ x,f x^2 ≤ ∑ x,∑ y,f x*A x y*f y := by
  classical
  let g := extendZero ι f
  have norm : ∑ y,g y^2 = ∑ x,f x^2 := by
    simpa only [sq,g,restrict_extend] using extend_dot ι f g
  have form : (∑ y,∑ z,g y*R y z*g z) = ∑ x,∑ z,f x*R (ι x) (ι z)*f z := by
    have inner (y : Y) : ∑ z,g y*R y z*g z = g y * ∑ z,f z * R y (ι z) := by
      rw [← extend_dot ι f (fun z => R y z),mul_sum]
      exact sum_congr rfl fun z _ => by ring
    simp only [inner]
    rw [extend_dot ι f]
    simp only [mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by ring
  have h := hlo g
  rw [form,norm] at h
  let D := fun x y => t*R (ι x) (ι y)-A x y
  have hh (x : X) : ∑ y,|D x y| ≤ d := by
    simp only [D,abs_of_nonneg (sub_nonneg.mpr (hdom _ _)),sum_sub_distrib,← mul_sum]
    have hi : (∑ y,R (ι x) (ι y)) ≤ ∑ y,R (ι x) y := by
      rw [← sum_image ι.injective.injOn]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hr _ y
    linarith only [mul_le_mul_of_nonneg_left (hi.trans (hrow _)) ht,harow x]
  have hD := Sarkozy.SignedDecomp.schur_bound D hd hh
    (fun y => by simpa only [D,hsym _ y] using hh y) f f
  rw [Real.mul_self_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hD
  have eq : (∑ x,∑ y,f x*D x y*f y) = t*(∑ x,∑ y,f x*R (ι x) (ι y)*f y)-(∑ x,∑ y,f x*A x y*f y) := by
    simp only [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by dsimp [D]; ring
  rw [eq] at hD
  nlinarith only [mul_le_mul_of_nonneg_left h ht,(le_abs_self _).trans hD]

end Compression
end Sarkozy.RecordInduction.MiddleRoot.L10.Incidence
