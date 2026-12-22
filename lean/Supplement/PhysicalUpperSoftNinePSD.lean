module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

/-! Exact rational symmetric elimination for the realified Schur tests of
the soft nine-label comparisons. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.PSD
open Finset Matrix
open scoped BigOperators

abbrev Table (n : ℕ) := Vector (Vector ℚ n) n

def entry {n : ℕ} (A : Table n) (i j : Fin n) : ℚ := A[i.val][j.val]

def next {n : ℕ} (A : Table (n+1)) : Table n :=
  Vector.ofFn fun i => Vector.ofFn fun j => (entry A i.succ j.succ)-(entry A i.succ 0)*(entry A 0 j.succ)/(entry A 0 0)

def check : {n : ℕ} → Table n → Bool
  | 0,_ => true
  | n+1,A => decide (0<(entry A 0 0) ∧ ∀ i : Fin n,(entry A i.succ 0)=(entry A 0 i.succ)) && check (next A)

noncomputable def form {n : ℕ} (A : Table n) (x : Fin n → ℝ) :=
  ∑ i, ∑ j,(((entry A i j):ℚ):ℝ)*x i*x j

private theorem next_entry {n : ℕ} (A : Table (n+1)) (i j : Fin n) :
    entry (next A) i j = entry A i.succ j.succ-entry A i.succ 0*entry A 0 j.succ/entry A 0 0 := by
  simp [next,entry]

private theorem tail_difference {n : ℕ} (A : Table (n+1)) (x : Fin n → ℝ)
    (sym : ∀ i : Fin n,(entry A i.succ 0)=(entry A 0 i.succ)) :
    form (next A) x = (∑ i,∑ j,(((entry A i.succ j.succ):ℚ):ℝ)*x i*x j) -
      (∑ i,(((entry A 0 i.succ):ℚ):ℝ)*x i)^2/(((entry A 0 0):ℚ):ℝ) := by
  unfold form
  simp only [next_entry,Rat.cast_sub,Rat.cast_div,Rat.cast_mul,sub_mul,sum_sub_distrib]
  congr 1
  rw [pow_two,sum_mul,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [sym]
  ring

private theorem split_form {n : ℕ} (A : Table (n+1)) (x : Fin (n+1) → ℝ)
    (sym : ∀ i : Fin n,(entry A i.succ 0)=(entry A 0 i.succ)) :
    form A x = (((entry A 0 0):ℚ):ℝ)*(x 0)^2 + 2*x 0*(∑ i : Fin n,(((entry A 0 i.succ):ℚ):ℝ)*x i.succ) +
      ∑ i : Fin n,∑ j : Fin n,(((entry A i.succ j.succ):ℚ):ℝ)*x i.succ*x j.succ := by
  unfold form
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ (n:=n),sum_add_distrib,sym]
  rw [show (∑ i : Fin n,(((entry A 0 i.succ):ℚ):ℝ)*x 0*x i.succ)=x 0*∑ i : Fin n,(((entry A 0 i.succ):ℚ):ℝ)*x i.succ by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring,←sum_mul]
  ring

/-- A successful elimination gives a nonnegative real quadratic form. -/
theorem sound {n : ℕ} (A : Table n) (h : check A=true) (x : Fin n → ℝ) : 0≤form A x := by
  induction n with
  | zero => simp [form]
  | succ n ih =>
    obtain ⟨⟨hd,hs⟩,hnext⟩ : (0<(entry A 0 0) ∧ ∀ i : Fin n,(entry A i.succ 0)=(entry A 0 i.succ)) ∧ check (next A)=true := by
      simpa only [check,Bool.and_eq_true,decide_eq_true_eq] using h
    have d : (0:ℝ) < (((entry A 0 0):ℚ):ℝ) := by exact_mod_cast hd
    have hrem := ih (next A) hnext (fun i => x i.succ)
    rw [tail_difference _ _ hs] at hrem
    rw [split_form _ _ hs]
    let l := ∑ i : Fin n,(((entry A 0 i.succ):ℚ):ℝ)*x i.succ
    have square : (0:ℝ) ≤ ((((entry A 0 0):ℚ):ℝ)*x 0+l)^2/(((entry A 0 0):ℚ):ℝ) := div_nonneg (sq_nonneg _) d.le
    apply le_trans (add_nonneg hrem square)
    apply le_of_eq
    dsimp only [l]
    field_simp
    ring

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.PSD
