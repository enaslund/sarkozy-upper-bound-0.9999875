module

public import Supplement.SelectedUpperRowDoubleVerified

/-! Change of marginal for a joint law restricted to two coordinate supports. -/
@[expose] public section
open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Thin
open Finset Sarkozy.FiveType Sarkozy.Peyre
variable {X : Type} [Fintype X]

open Classical in
noncomputable def cut (P : X → Prop) (f : X → ℝ) (x : X) : ℝ := if P x then f x else 0

theorem side (μ ν : FiniteLaw X) (P : X → Prop) {t d Z : ℝ} (ht : 0<t) (hd : 0≤d)
    (off : ∀ x, ¬P x → ν.weight x=0)
    (row : ∀ x,P x → t*μ.weight x ≤ Z*ν.weight x ∧ Z*ν.weight x ≤ (t+d)*μ.weight x)
    (f : X→ℝ) (hf : ν.expect f=0) (h2 : ν.expect (fun x=>f x^2)=1) :
    |μ.expect (cut P f)| ≤ d/t*√(Z/t) ∧ μ.expect (fun x=>cut P f x^2) ≤ Z/t := by
  classical
  let F := cut P f
  have e (x) : ν.weight x*F x=ν.weight x*f x := by
    by_cases hx : P x
    · simp only [F,cut,ite_eq_left hx]
    · simp [off x hx]
  have hterm (x) : t*(μ.weight x*F x^2) ≤ Z*(ν.weight x*f x^2) := by
    by_cases hx : P x
    · simpa only [F,cut,ite_eq_left hx,mul_assoc] using mul_le_mul_of_nonneg_right (row x hx).1 (sq_nonneg (f x))
    · simp [F,cut,hx,off x hx]
  have hsq : μ.expect (fun x=>F x^2) ≤ Z/t := by
    rw [le_div_iff₀ ht,mul_comm]
    have h := sum_le_sum (fun x (_ : x∈univ) => hterm x)
    simp only [←mul_sum] at h
    change t*μ.expect (fun x=>F x^2) ≤ Z*ν.expect (fun x=>f x^2) at h
    simpa only [h2,mul_one] using h
  refine ⟨?_,hsq⟩
  have hr (x) : |t*(μ.weight x*F x)-Z*(ν.weight x*f x)| ≤ d*(μ.weight x* |F x|) := by
    rw [←e x]
    have hyp (hh : P x) := row x hh
    by_cases hx : P x
    · rw [←mul_assoc,←mul_assoc,←sub_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr (hyp hx).1),←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      linarith only [(hyp hx).2]
    · simp [F,cut,hx]
  have Z0 : Z*ν.expect f=0 := by rw [hf,mul_zero]
  have hav : |t*μ.expect F| ≤ d*μ.expect (fun x=>|F x|) := by
    rw [←sub_zero (t*_),←Z0]
    unfold FiniteLaw.expect
    rw [mul_sum,mul_sum,←sum_sub_distrib,mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _=>hr x)
  have hnorm := Cuts.abs_expect_le_nrm μ (fun x=>|F x|)
  change |μ.expect (fun x=>|F x|)|≤√(μ.expect (fun x=>|F x| * |F x|)) at hnorm
  simp only [abs_of_nonneg (μ.expect_nonneg (fun _ => abs_nonneg _)),←sq,sq_abs] at hnorm
  rw [abs_mul,abs_of_pos ht] at hav
  rw [div_mul_eq_mul_div,le_div_iff₀ ht,mul_comm]
  exact hav.trans (mul_le_mul_of_nonneg_left (hnorm.trans (Real.sqrt_le_sqrt hsq)) hd)

end Sarkozy.RecordInduction.UpperPrime.JointRows.Thin
