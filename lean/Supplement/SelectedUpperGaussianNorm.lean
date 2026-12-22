module

public import Sarkozy.SpectralD.GaussianCertificate
public import Sarkozy.SpectralC.MatrixNorms

/-! A squared singular-value certificate for a matrix with Gaussian integer
entries. The certificate verifies positivity of n²I−q²M*M. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.GaussianNorm

open Finset Sarkozy.SpectralC Sarkozy.SpectralD
open scoped BigOperators ComplexConjugate

variable {U : Type*} [Fintype U] [DecidableEq U]

def residualRe (R I : U → U → ℤ) (n q : ℕ) (i j : U) : ℤ :=
  (if i=j then (n:ℤ)^2 else 0) - (q:ℤ)^2*gramReal R I i j

def residualIm (R I : U → U → ℤ) (q : ℕ) (i j : U) : ℤ :=
  -((q:ℤ)^2*gramImag R I i j)

/-- Positivity of the integer residual bounds the operator norm over ℂ. -/
theorem norm_of_residual (R I : U → U → ℤ) (n q : ℕ) (hq : 0 < q)
    (h : ∀ x : U → ℂ, 0 ≤ (qform (fun i j =>
      gaussian (residualRe R I n q i j) (residualIm R I q i j)) x).re) :
    NormLe (fun i j => gaussian (R i j) (I i j)) ((n:ℝ)/q) := by
  let M := fun i j => gaussian (R i j) (I i j)
  have hmat (i j : U) : gaussian (residualRe R I n q i j) (residualIm R I q i j) =
      (if i=j then (((n:ℝ)^2:ℝ):ℂ) else 0) - ((q:ℂ)^2)*factorGram M i j := by
    rw [←gaussian_gram R I]
    by_cases hij : i=j
    all_goals
      apply Complex.ext <;> simp [residualRe,residualIm,gaussian,hij,pow_two,Complex.mul_re,Complex.mul_im]
  intro y x
  have hs := h x
  simp_rw [hmat] at hs
  rw [qform_shift] at hs
  have hscale : qform (fun i j => (q:ℂ)^2*factorGram M i j) x =
      (q:ℂ)^2*qform (factorGram M) x := by
    unfold qform
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [hscale,factorGram_qform] at hs
  have hQ : ((q:ℝ)^2)*∑ i, ‖mulV M x i‖^2 ≤ (n:ℝ)^2*∑ i, ‖x i‖^2 := by
    simpa [mulV,pow_two,Complex.mul_re,Complex.mul_im,sub_nonneg] using hs
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have hnorm : vnorm (mulV M x) ≤ ((n:ℝ)/q)*vnorm x := by
    apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (vnorm_nonneg _))
    rw [mul_pow,vnorm_sq,vnorm_sq,div_pow,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hq0)]
    linarith
  change ‖bform M y x‖ ≤ _
  rw [bform_mulV]
  calc _ ≤ ∑ i, ‖y i‖*‖mulV M x i‖ := by
             apply (norm_sum_le _ _).trans_eq
             apply sum_congr rfl
             intro i _
             rw [norm_mul,Complex.norm_conj]
       _ ≤ vnorm y * vnorm (mulV M x) := Real.sum_mul_le_sqrt_mul_sqrt univ _ _
       _ ≤ ((n:ℝ)/q)*vnorm y*vnorm x :=
             (mul_le_mul_of_nonneg_left hnorm (vnorm_nonneg _)).trans_eq (by ring)

end Sarkozy.RecordInduction.UpperPrime.GaussianNorm
