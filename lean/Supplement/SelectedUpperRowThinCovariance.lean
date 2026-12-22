module

public import Supplement.SelectedUpperRowThinMoments

/-! Conditioning a correlated pair on two supports and a sparse joint exclusion. -/
@[expose] public section
open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Thin
open Finset Sarkozy.FiveType Sarkozy.Peyre Sarkozy.JointRows
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

noncomputable abbrev left (μ : FiniteLaw (X×Y)) := μ.map Prod.fst
noncomputable abbrev right (μ : FiniteLaw (X×Y)) := μ.map Prod.snd

omit [DecidableEq Y] in
theorem left_expect (μ : FiniteLaw (X×Y)) (f : X→ℝ) :
    (left μ).expect f=μ.expect (fun z=>f z.1) := FiniteLaw.expect_map .. 
omit [DecidableEq X] in
theorem right_expect (μ : FiniteLaw (X×Y)) (g : Y→ℝ) :
    (right μ).expect g=μ.expect (fun z=>g z.2) := FiniteLaw.expect_map ..

omit [DecidableEq Y] in
theorem left_weight (μ : FiniteLaw (X×Y)) (x : X) :
    (left μ).weight x=∑ y,μ.weight (x,y) := by
  simp only [left,FiniteLaw.map,Fintype.sum_prod_type]
  rw [sum_comm]
  simp
omit [DecidableEq X] in
theorem right_weight (μ : FiniteLaw (X×Y)) (y : Y) :
    (right μ).weight y=∑ x,μ.weight (x,y) := by
  simp [right,FiniteLaw.map,Fintype.sum_prod_type]

theorem norm_sq_formula {A : Type} [Fintype A] (μ : FiniteLaw A) (f : A→ℝ) :
    nrm μ f=√(μ.expect (fun x=>f x^2)) := by simp only [FiveType.nrm,FiveType.ip,sq]

theorem raw (μ : FiniteLaw (X×Y)) {c : ℝ} (hc : 0≤c) (hcorr : CorrLe μ Prod.fst Prod.snd c)
    (f : X→ℝ) (g : Y→ℝ) :
    |μ.expect (fun z=> f z.1*g z.2)| ≤ c*nrm (left μ) f*nrm (right μ) g+
      |(left μ).expect f| * |(right μ).expect g| := by
  let a := (left μ).expect f
  let b := (right μ).expect g
  have he : μ.expect (fun z=>f z.1*g z.2) =
      μ.expect (fun z=>cen (left μ) f z.1*cen (right μ) g z.2)+a*b := by
    have pt (z : X×Y) : f z.1*g z.2 = cen (left μ) f z.1*cen (right μ) g z.2+
      (f z.1*b+a*g z.2-a*b) := by dsimp [cen,a,b]; ring
    simp_rw [pt]
    rw [FiniteLaw.expect_add,FiniteLaw.expect_sub,FiniteLaw.expect_add,FiniteLaw.expect_mul_const,
      FiniteLaw.expect_const_mul,FiniteLaw.expect_const,←left_expect,←right_expect]
    dsimp only [a,b]; ring
  rw [he]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  refine add_le_add ?_ le_rfl
  have h := hcorr (cen (left μ) f) (cen (right μ) g) (by rw [←left_expect,expect_cen])
    (by rw [←right_expect,expect_cen])
  change _ ≤ c*√(μ.expect (fun z=>(cen (left μ) f z.1)^2))*√(μ.expect (fun z=>(cen (right μ) g z.2)^2)) at h
  rw [←left_expect μ (fun x=>(cen (left μ) f x)^2),←right_expect μ (fun y=>(cen (right μ) g y)^2)] at h
  simp only [←norm_sq_formula] at h
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (RowsA.nrm_cen_le ..) hc)
    (RowsA.nrm_cen_le ..) (Real.sqrt_nonneg _) (mul_nonneg hc (FiveType.nrm_nonneg _ _)))

/-- A sum bound for the joint mass deleted on the retained rectangle. -/
theorem loss {D : X→Y→ℝ} (hD : ∀ x y,0≤D x y) (μ : FiniteLaw (X×Y)) {u : ℝ}
    (hl : ∀ x, ∑ y,D x y≤u*(left μ).weight x) (hr : ∀ y, ∑ x,D x y≤u*(right μ).weight y)
    (f : X→ℝ) (g : Y→ℝ) :
    |∑ x,∑ y,D x y*(f x*g y)| ≤ u*((left μ).expect (fun x=>f x^2)+(right μ).expect (fun y=>g y^2))/2 := by
  have hpoint (x y) : |D x y*(f x*g y)|≤(D x y*f x^2+D x y*g y^2)/2 := by
    rw [abs_mul,abs_of_nonneg (hD ..),abs_mul]
    nlinarith only [mul_nonneg (hD x y) (sq_nonneg (|f x|-|g y|)),sq_abs (f x),sq_abs (g y),
      congrArg (fun a : ℝ=>D x y*a) (sq_abs (f x)),congrArg (fun a : ℝ=>D x y*a) (sq_abs (g y))]
  have h1 := sum_le_sum fun x (_ : x∈univ) => mul_le_mul_of_nonneg_right (hl x) (sq_nonneg (f x))
  have h2 := sum_le_sum fun y (_ : y∈univ) => mul_le_mul_of_nonneg_right (hr y) (sq_nonneg (g y))
  simp only [sum_mul,mul_assoc] at h1 h2
  rw [←mul_sum] at h1 h2
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun x _ => (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun y _=>hpoint x y)))).trans
  simp only [←sum_div,sum_add_distrib]
  rw [sum_comm (f:=fun x y=>D x y*g y^2)]
  unfold FiniteLaw.expect
  linarith only [h1,h2]

end Sarkozy.RecordInduction.UpperPrime.JointRows.Thin
