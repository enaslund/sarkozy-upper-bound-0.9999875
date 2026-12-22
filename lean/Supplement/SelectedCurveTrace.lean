module

public import Supplement.SelectedMovingOpen
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Finite-dimensional form of the tame trace calculation of §15. The
Frobenius matrices need not be diagonalizable. Their eigenvalues are
counted with algebraic multiplicity. -/
@[expose] public section

namespace Sarkozy.Target.MovingTrace

open Finset

theorem norm_trace_le_of_weights {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (radius : ℝ)
    (weights : ∀ z ∈ F.charpoly.roots, ‖z‖ ≤ radius) : ‖F.trace‖ ≤ n * radius := by
  rw [Matrix.trace_eq_sum_roots_charpoly]
  apply (norm_multiset_sum_le _).trans
  have h := Multiset.sum_le_card_nsmul (F.charpoly.roots.map fun z => ‖z‖) radius (by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hy
    exact weights z hz)
  simpa [IsAlgClosed.card_roots_eq_natDegree,nsmul_eq_mul] using h

/-- Compactly supported Frobenius in degrees one and two on a punctured
affine line. The Euler identity is the tame Grothendieck–Ogg–Shafarevich
formula, with infinity included. The radius is the weight bound in degree one. -/
structure CurveTrace {p : ℕ} [NeZero p] (B : Finset (ZMod p)) (rank top : ℕ)
    (radius : ℝ) (localTrace : ZMod p → ℂ) where
  middle : ℕ
  frobOne : Matrix (Fin middle) (Fin middle) ℂ
  frobTwo : Matrix (Fin top) (Fin top) ℂ
  euler : (top : ℤ) - middle = (rank : ℤ) * (1 - B.card)
  lefschetz : ∑ x ∈ Bᶜ, localTrace x = frobTwo.trace - frobOne.trace
  weights : ∀ z ∈ frobOne.charpoly.roots, ‖z‖ ≤ radius

theorem CurveTrace.tame_bound {p rank top : ℕ} [NeZero p] {B : Finset (ZMod p)} {radius : ℝ}
    {localTrace : ZMod p → ℂ} (C : CurveTrace B rank top radius localTrace) (htop : top = 0) :
    (C.middle : ℝ) = rank * ((B.card : ℝ) - 1) ∧
    ‖∑ x ∈ Bᶜ, localTrace x‖ ≤ rank * ((B.card : ℝ) - 1) * radius := by
  subst top
  have e : (C.middle : ℤ) = rank * ((B.card : ℤ) - 1) := by
    have h := C.euler
    push_cast at h
    linarith
  have er : (C.middle : ℝ) = rank * ((B.card : ℝ) - 1) := by exact_mod_cast e
  refine ⟨er,?_⟩
  rw [C.lefschetz, show C.frobTwo.trace = 0 by simp [Matrix.trace],zero_sub,norm_neg,← er]
  exact norm_trace_le_of_weights C.frobOne radius C.weights

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

/-- Physical local traces after removing the finite punctures. -/
noncomputable def firstLocal (S A : Finset K) (x : K) : ℂ :=
  ((-(p : ℝ) * (chiA p A x * tau p S x) : ℝ) : ℂ)

noncomputable def secondLocal (S T A : Finset K) (x : K) : ℂ :=
  (((p : ℝ)^2 * (chiA p A x * tau p S x * tau p T x) : ℝ) : ℂ)

theorem openFirst_of_curve {S A : Finset K} {top : ℕ}
    (C : CurveTrace (S ∪ A) (gam S.card) top p (firstLocal S A)) (htop : top = 0) : OpenFirst S A := by
  have h := (C.tame_bound htop).2
  simp only [firstLocal,← Complex.ofReal_sum,← mul_sum,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)] at h
  rw [mul_comm (gam S.card : ℝ),mul_comm _ (p : ℝ)] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr ‹Fact p.Prime›.out.pos)

theorem openSecond_of_curve {S T A : Finset K} {top : ℕ}
    (C : CurveTrace (S ∪ T ∪ A) (gam S.card * gam T.card) top
      ((p : ℝ) * Real.sqrt p) (secondLocal S T A)) (htop : top = 0) : OpenSecond S T A := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr ‹Fact p.Prime›.out.pos
  have hq : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp
  have h := (C.tame_bound htop).2
  simp only [secondLocal,← Complex.ofReal_sum,← mul_sum,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p),Nat.cast_mul] at h
  let n := |∑ x ∈ (S ∪ T ∪ A)ᶜ, chiA p A x * tau p S x * tau p T x|
  let k := (((S ∪ T ∪ A).card : ℝ) - 1) * gam S.card * gam T.card
  have h' : (p:ℝ)^2*n ≤ k * ((p:ℝ)*Real.sqrt p) := by
    dsimp [n,k]
    linarith only [h]
  change n ≤ k * (1 / Real.sqrt p)
  rw [← div_eq_mul_one_div, le_div_iff₀ hq]
  apply le_of_mul_le_mul_left (a := (p:ℝ)*Real.sqrt p) _ (mul_pos hp hq)
  calc
    _ = (p:ℝ)^2 * n := by nlinarith only [congrArg (fun y : ℝ => (p:ℝ)*n*y) (Real.sq_sqrt hp.le)]
    _ ≤ _ := h'.trans_eq (mul_comm _ _)

end Sarkozy.Target.MovingTrace
