module

public import Supplement.PhysicalUpperSoftNineSchur

/-! The signed Hermitian block bound supplied by the two Schur tests. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Matrix Sarkozy.SpectralD.StarMatrix Sarkozy.UpperReference.Observed Sarkozy.SpectralC
open scoped BigOperators ComplexConjugate ComplexOrder

noncomputable def full (O N : Coeff) (skew : Bool) : Matrix (I ⊕ (supports I)) (I ⊕ (supports I)) ℂ :=
  fromBlocks (Y O N skew) (B O N skew) (B O N skew)ᴴ 0

theorem squared_test (O N : Coeff) (k : ℚ) (skew sign : Bool) (hk : 0<k)
    (h : PSD.check (realTest O N k skew sign)=true) :
    (((((k:ℂ)^2) • (1 : Matrix I I ℂ)) - B O N skew*(B O N skew)ᴴ) +
      ((signQ sign:ℂ)*(k:ℂ)) • Y O N skew).PosSemidef := by
  have kn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have kp : (0:ℂ) ≤ (k:ℂ) := by
    apply Complex.nonneg_iff.mpr
    simpa using (show (0:ℝ) ≤ (k:ℝ) by exact_mod_cast hk.le)
  have hp := (test_positive O N k skew sign h).smul kp
  convert hp using 1
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,B_gram,testMatrix,Matrix.one_apply]
  push_cast
  split_ifs <;> (push_cast; field_simp)
  simp

/-- The full singleton and higher-star blocks on the shared feature space. -/
theorem norm_from_checks (O N : Coeff) (k : ℚ) (skew : Bool) (hk : 0<k)
    (checks : ∀ sign, PSD.check (realTest O N k skew sign)=true) :
    NormLe (fun i j => full O N skew i j) (k:ℝ) := by
  have hH : (full O N skew).IsHermitian := Matrix.IsHermitian.fromBlocks
    (Y_hermitian O N skew) (by simp) Matrix.isHermitian_zero
  have hr : 0<(k:ℝ) := by exact_mod_cast hk
  have tests := gates_of_tests (Y O N skew) (B O N skew) hr
  have minus := squared_test O N k skew false hk (checks false)
  have plus := squared_test O N k skew true hk (checks true)
  simp only [signQ,Bool.false_eq_true,ite_false,Rat.cast_neg,Rat.cast_one,neg_one_mul,neg_smul,←sub_eq_add_neg] at minus
  simp only [signQ,ite_true,Rat.cast_one,one_mul] at plus
  obtain ⟨hm,hp⟩ := tests (by simpa using minus) (by simpa using plus)
  exact normLe_of_gates _ hH hr.le hm hp

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
