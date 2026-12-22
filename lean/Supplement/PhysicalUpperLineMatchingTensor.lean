module

public import Supplement.PhysicalUpperLineMatchingPrime

/-! Tensor the six strict Paley edges on the uniform six-coordinate chart.
The ordered covariance has the one-edge norm. The symmetric covariance,
before permuting the target coordinates, is of second order. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.ConstantLine
open Finset Matrix Sarkozy.NormBoundsPaper Sarkozy.Recentering Sarkozy.F7Repair Sarkozy.SpectralC
open Sarkozy.SignedGram Sarkozy.IndexSupport Nine.Soft.Stars.Insertion
open Sarkozy.NormBoundsPaper2 (chg chg1 change_le)
open Nine.Strict (matrixOf matrix_form nrm_sum)
variable {p : ℕ} [Fact p.Prime]
noncomputable abbrev u6 (p : ℕ) [NeZero p] := FiniteLaw.uniform (Y p)
theorem u6weight (x : Y p) : (u6 p).weight x=(1/(p:ℝ))^6 := by
  simp [u6,FiniteLaw.uniform,ZMod.card,one_div]
noncomputable def tensorForm (h3 : p%4=3) (f g : Y p→ℝ) :=
  f ⬝ᵥ (piKron (fun _ : ZMod 6 =>matrixOf (paleyPair h3)) *ᵥ g)

private theorem ip_uniform (f : Y p→ℝ) :
    √(NormBoundsPaper2.ip (fun _ : ZMod 6=>(u1 p).weight) f f)=nrm (u6 p) f := by
  unfold NormBoundsPaper2.ip nrm Recentering.ip FiniteLaw.expect
  congr 1
  simp only [Matrix.mulVec_diagonal,dotProduct]
  apply sum_congr rfl
  intro x _
  simp only [Mixing.prodW,uweight,prod_const,card_univ,ZMod.card,u6weight]
  ring

private theorem independent (f g : Y p→ℝ) :
    f ⬝ᵥ (piKron (fun _ : ZMod 6=>matrixOf ((u1 p).product (u1 p))) *ᵥ g)=
      (u6 p).expect f*(u6 p).expect g := by
  unfold Matrix.mulVec dotProduct FiniteLaw.expect
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [piKron_apply,matrixOf,FiniteLaw.product,uweight,prod_const,card_univ,ZMod.card,u6weight]
  ring

omit [Fact p.Prime] in
theorem radii (hp : 2^47≤p) : 0≤rho p ∧ rho p≤(100002/100000)*rp p ∧
    0≤rp p ∧ rp p≤1/8000000 ∧ 1/((p:ℝ)-1)≤2*rp p^2 := by
  obtain ⟨hr,small⟩ := Nine.Soft.Stars.Frame.radius hp
  have h1 : 0≤Nine.Soft.Stars.Frame.single p := by unfold Nine.Soft.Stars.Frame.single;positivity
  have left := LineEdge.sharp_radius hp
  have rr : 0≤rho p := Real.sqrt_nonneg _
  refine ⟨rr,by nlinarith only [left,mul_nonneg rr h1],hr,small,?_⟩
  have h : (2:ℝ)≤p := by exact_mod_cast (show 2≤p by omega)
  rw [SpectralD.rp_sq,inv_eq_one_div]
  calc 1/((p:ℝ)-1) ≤ 2/(p:ℝ) := (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
       _ = _ := by ring

private theorem base_bounds (h3 : p%4=3) (hp : 2^47≤p) (sym : Bool) (f g : Y p→ℝ) :
    let a : ℝ := if sym then 1/2 else 1
    let b : ℝ := if sym then 1/2 else 0
    let e := if sym then 2*rp p^2 else rho p
    |a*tensorForm h3 f g+b*tensorForm h3 g f-(u6 p).expect f*(u6 p).expect g| ≤ e*nrm (u6 p) f*nrm (u6 p) g := by
  intro a b e
  let P := paleyPair h3
  let U := u1 p
  let C := U.product U
  have crows (x) : mX C x=U.weight x ∧ mY C x=U.weight x := by
    constructor
    · change ∑ y,U.weight x*U.weight y=_
      rw [←mul_sum,U.total,mul_one]
    · change ∑ y,U.weight y*U.weight x=_
      rw [←sum_mul,U.total,one_mul]
  have CF (u v : ZMod p→ℝ) : form C u v=U.expect u*U.expect v := FiniteLaw.expect_product_mul ..
  obtain ⟨r0,rup,s0,sup,eta⟩ := radii hp
  have r1 : rho p≤1 := by linarith
  have s2 : rho p^2≤2*rp p^2 := by
    have h := pow_le_pow_left₀ r0 rup 2
    rw [mul_pow] at h
    nlinarith only [h,sq_nonneg (rp p)]
  have hP := matrix_bound P U (paley_marginals h3) r0 fun u v _ hv=>paley_bound h3 u v hv
  have hC : CentredNorm U.weight (matrixOf C) 0 := by
    apply matrix_bound C U crows le_rfl
    intro u v hu _
    simp only [CF,hu,zero_mul,abs_zero,le_refl]
  have single (u v : ZMod p→ℝ) (hu : U.expect u=0) (hv : U.expect v=0) :
      |chg1 (matrixOf P) (matrixOf C) a b 1 u v|≤e*√(∑ x,U.weight x*u x^2)*√(∑ x,U.weight x*v x^2) := by
    simp only [chg1,matrix_form,CF,hu,zero_mul,sub_zero,mul_zero,nrm_sum]
    cases sym
    · simpa [a,b,e,P] using paley_bound h3 u v hv
    · have h := (paley_sym h3 u v hv).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right eta (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      dsimp [a,b,e,P]
      convert h using 2
      ring
  have h := change_le (m:=fun _ : ZMod 6=>U.weight) (fun _=>U.nonneg) (fun _=>U.total)
    (P:=fun _=>matrixOf P) (C:=fun _=>matrixOf C)
    ⟨fun _ x=>(paley_marginals h3 x).1,fun _ x=>(paley_marginals h3 x).2⟩
    ⟨fun _ x=>(crows x).1,fun _ x=>(crows x).2⟩ (fun _ x y=>P.nonneg (x,y)) (fun _ x y=>C.nonneg (x,y))
    (α₁:=a) (α₂:=b) (β:=1) (by cases sym <;> norm_num [a,b]) r0 r1 (by norm_num : (0:ℝ)≤0) (by norm_num)
    (fun _=>hP) (fun _=>hC) (show 0≤e by cases sym <;> simp [e,r0,sq_nonneg])
    (by cases sym <;> norm_num [a,b,e] <;> first | exact s2 | nlinarith only [mul_nonneg r0 (sub_nonneg.mpr r1)])
    (fun _=>single) (fun _=>0) f g
  simpa only [chg,tensorForm,independent,ip_uniform,one_mul,P,C,U] using h

theorem tensor_bound (hp : 2^47≤p) (h3 : p%4=3) (f g : Y p→ℝ) :
    |tensorForm h3 f g-(u6 p).expect f*(u6 p).expect g|≤rho p*nrm (u6 p) f*nrm (u6 p) g := by
  simpa only [Bool.false_eq_true,ite_false,one_mul,zero_mul,add_zero] using base_bounds h3 hp false f g

theorem tensor_sym (hp : 2^47≤p) (h3 : p%4=3) (f g : Y p→ℝ) :
    |(tensorForm h3 f g+tensorForm h3 g f)/2-(u6 p).expect f*(u6 p).expect g|≤2*rp p^2*nrm (u6 p) f*nrm (u6 p) g := by
  have h := base_bounds h3 hp true f g
  simp only [ite_true] at h
  convert h using 2
  ring

end Sarkozy.RecordInduction.UpperRepair.ConstantLine
