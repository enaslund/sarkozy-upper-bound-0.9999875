module

public import Supplement.SelectedUpperRowThinCovariance

/-! A deletion estimate that charges only excluded pairs inside the two tested supports. -/
@[expose] public section
open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Thin
open Finset Sarkozy.FiveType Sarkozy.Peyre Sarkozy.JointRows
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

open Classical in
noncomputable def removed (μ ν : FiniteLaw (X×Y)) (Z : ℝ) (P : X→Prop) (Q : Y→Prop) (x y) :=
  if P x ∧ Q y then μ.weight (x,y)-Z*ν.weight (x,y) else 0

theorem corr (μ ν : FiniteLaw (X×Y)) (P : X→Prop) (Q : Y→Prop) {c u Z t d : ℝ}
    (hc : 0≤c) (hu : 0≤u) (hZ : 0<Z) (ht : 0<t) (hd : 0≤d)
    (h : CorrLe μ Prod.fst Prod.snd c)
    (hwt : ∀ x y, Z*ν.weight (x,y)≤μ.weight (x,y))
    (off : ∀ x y, ¬(P x ∧ Q y) → ν.weight (x,y)=0)
    (rows : ∀ x,P x → t*(left μ).weight x ≤ Z*(left ν).weight x ∧ Z*(left ν).weight x ≤ (t+d)*(left μ).weight x)
    (cols : ∀ y,Q y → t*(right μ).weight y ≤ Z*(right ν).weight y ∧ Z*(right ν).weight y ≤ (t+d)*(right μ).weight y)
    (delL : ∀ x, ∑ y,removed μ ν Z P Q x y ≤ u*(left μ).weight x)
    (delR : ∀ y, ∑ x,removed μ ν Z P Q x y ≤ u*(right μ).weight y) :
    CorrLe ν Prod.fst Prod.snd ((c+(d/t)^2+u)/t) := by
  classical
  apply corrLe_of_maxCorr_le
  apply Real.sSup_le _ (div_nonneg (add_nonneg (add_nonneg hc (sq_nonneg _)) hu) ht.le)
  rintro _ ⟨f,g,hf,hg,hf2,hg2,rfl⟩
  let F := cut P f
  let G := cut Q g
  let D := removed μ ν Z P Q
  let N := √(Z/t)
  have hN : N^2=Z/t := Real.sq_sqrt (div_nonneg hZ.le ht.le)
  have l := side (left μ) (left ν) P ht hd (fun x hx => by
    rw [left_weight]; exact sum_eq_zero fun y _=>off x y (fun z=>hx z.1)) rows f
    ((left_expect ν f).trans hf) ((left_expect ν _).trans hf2)
  have r := side (right μ) (right ν) Q ht hd (fun y hy => by
    rw [right_weight]; exact sum_eq_zero fun x _=>off x y (fun z=>hy z.2)) cols g
    ((right_expect ν g).trans hg) ((right_expect ν _).trans hg2)
  have hnF : nrm (left μ) F ≤ N := by rw [norm_sq_formula]; exact Real.sqrt_le_sqrt l.2
  have hnG : nrm (right μ) G ≤ N := by rw [norm_sq_formula]; exact Real.sqrt_le_sqrt r.2
  have hboth := mul_le_mul (mul_le_mul_of_nonneg_left hnF hc) hnG (Real.sqrt_nonneg _)
    (mul_nonneg hc (Real.sqrt_nonneg _))
  have hmean := mul_le_mul l.1 r.1 (abs_nonneg _) (mul_nonneg (div_nonneg hd ht.le) (Real.sqrt_nonneg _))
  have hraw := raw μ hc h F G
  have hB : |μ.expect (fun z=>F z.1*G z.2)|≤c*N^2+(d/t)^2*N^2 := by
    dsimp only [N,F,G] at *
    nlinarith only [hraw,hboth,hmean]
  have d0 (x y) : 0≤ D x y := by dsimp only [D,removed]; split <;> first | exact sub_nonneg.mpr (hwt x y) | exact le_rfl
  have hrem := loss d0 μ delL delR F G
  have hr : |∑ x,∑ y,D x y*(F x*G y)|≤u*N^2 := by
    apply hrem.trans
    rw [hN]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_left (add_le_add l.2 r.2) hu])
  have he : Z*ν.expect (fun z=>f z.1*g z.2)=μ.expect (fun z=>F z.1*G z.2)-∑ x,∑ y,D x y*(F x*G y) := by
    simp only [FiniteLaw.expect,Fintype.sum_prod_type,Finset.mul_sum,←sum_sub_distrib]
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro y _
    by_cases hp : P x∧Q y
    · simp only [D,removed,F,G,cut,ite_eq_left hp,ite_eq_left hp.1,ite_eq_left hp.2]; ring
    · simp only [D,removed,ite_eq_right hp,off x y hp,zero_mul,mul_zero,sub_zero]
      rcases not_and_or.mp hp with hx|hy
      · simp [F,cut,hx]
      · simp [G,cut,hy]
  have habs : |(μ.expect (fun z=>F z.1*G z.2))-(∑ x,∑ y,D x y*(F x*G y))| ≤ |μ.expect (fun z=>F z.1*G z.2)|+|∑ x,∑ y,D x y*(F x*G y)| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (μ.expect (fun z=>F z.1*G z.2)) (-(∑ x,∑ y,D x y*(F x*G y)))
  rw [←he,abs_mul,abs_of_pos hZ] at habs
  have hh : Z* |ν.expect (fun z=>f z.1*g z.2)| ≤ (c+(d/t)^2+u)*(Z/t) := by
    rw [←hN]
    nlinarith only [habs,hB,hr]
  rw [show (c+(d/t)^2+u)*(Z/t)=Z*((c+(d/t)^2+u)/t) by ring] at hh
  exact (le_of_mul_le_mul_left hh hZ)

end Sarkozy.RecordInduction.UpperPrime.JointRows.Thin
