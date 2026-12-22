module

public import Sarkozy.UpperReference.ObservedNorm

/-! Integral square certificates for the two signed Schur tests of a star matrix. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.SignedGram

open Finset Matrix
open scoped ComplexConjugate ComplexOrder Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def castMatrix (A : V → V → ℤ) : Matrix V V ℂ := fun i j => (A i j : ℂ)

omit [Fintype V] [DecidableEq V] in
theorem hermitian (d : V → V → ℤ) (hd : ∀ i j,d j i = -d i j)
    (σ : ℂ) (hσ : σ=Complex.I ∨ σ= -Complex.I) : (σ • castMatrix d).IsHermitian := by
  have hs : conj σ = -σ := by rcases hσ with rfl|rfl <;> simp
  ext i j
  simp only [conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,map_mul,castMatrix,RCLike.star_def,
    hs,hd i j,Int.cast_neg,map_neg,map_intCast,neg_mul_neg]

theorem test (d g a b : V → V → ℤ) (w : V → ℕ) (q m n : ℕ) (hq : 0 < q) (hn : 0 < n)
    (hr : ∀ i j, ∑ t, (w t:ℤ)*(a t i*a t j+b t i*b t j) =
      (q:ℤ)*((m:ℤ)^2*(if i=j then 1 else 0)-(n:ℤ)^2*g i j))
    (hi : ∀ i j, ∑ t, (w t:ℤ)*(a t i*b t j-b t i*a t j) = (q:ℤ)*m*n*d i j)
    (σ : ℂ) (hσ : σ=Complex.I ∨ σ= -Complex.I) :
    ((((((m:ℝ)/n)^2):ℂ) • (1 : Matrix V V ℂ)) - castMatrix g + (((m:ℝ)/n):ℂ) • (σ • castMatrix d)).PosSemidef := by
  have hc : conj σ = -σ ∧ σ*σ = -1 := by rcases hσ with rfl|rfl <;> simp [Complex.I_mul_I]
  let Z : Matrix V V ℂ := fun t i => (a t i:ℂ)+σ*(b t i:ℂ)
  let W : Matrix V V ℂ := diagonal fun t => (w t:ℂ)
  have hW : W.PosSemidef := Matrix.PosSemidef.diagonal fun t => by
    change (0:ℂ) ≤ (w t:ℂ)
    exact_mod_cast Nat.zero_le _
  have hz := hW.conjTranspose_mul_mul_same Z
  have hentry (t i j : V) : conj (Z t i)*((w t:ℂ)*Z t j) =
      ((w t:ℤ)*(a t i*a t j+b t i*b t j):ℤ) + σ*(((w t:ℤ)*(a t i*b t j-b t i*a t j):ℤ):ℂ) := by
    dsimp only [Z]
    rw [map_add,map_mul,map_intCast,map_intCast,hc.1]
    push_cast
    linear_combination -((w t:ℂ)*(b t i:ℂ)*(b t j:ℂ))*hc.2
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let c : ℂ := (((q:ℝ)*(n:ℝ)^2):ℝ)
  have hmat : Zᴴ*W*Z = c •
      ((((((m:ℝ)/n)^2):ℂ) • (1 : Matrix V V ℂ)) - castMatrix g + (((m:ℝ)/n):ℂ) • (σ • castMatrix d)) := by
    ext i j
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp only [W,Matrix.diagonal_mul,Matrix.conjTranspose_apply,RCLike.star_def,hentry,
      sum_add_distrib,←mul_sum,←Int.cast_sum,hr,hi,c,Matrix.smul_apply,Matrix.add_apply,
      Matrix.sub_apply,smul_eq_mul,castMatrix,Matrix.one_apply]
    split_ifs <;> push_cast <;> field_simp
  rw [hmat] at hz
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc0 : c ≠ 0 := by dsimp only [c]; exact_mod_cast (by positivity : (q:ℝ)*(n:ℝ)^2 ≠ 0)
  have hinv : 0 ≤ c⁻¹ := by
    dsimp only [c]
    rw [←Complex.ofReal_inv]
    exact (RCLike.ofReal_nonneg (K:=ℂ)).mpr (inv_nonneg.mpr (mul_nonneg hqR.le (sq_nonneg _)))
  have h := hz.smul hinv
  rw [smul_smul,inv_mul_cancel₀ hc0,one_smul] at h
  exact h

end Sarkozy.RecordInduction.UpperPrime.SignedGram
