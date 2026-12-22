module

public import Sarkozy.UpperReference.ObservedNorm

/-! A joint sum-of-squares bound for the constant signed EL22 star matrix.
The Gram and singleton terms are tested together on the eighteen singleton sites. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.EL.MatrixCertificate

open Sarkozy.UpperReference.Observed Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

private def factorA : Vector (Vector ℤ 18) 18 :=
  #v[#v[24,0,24,0,24,0,-12,0,-12,0,-12,0,-12,0,-12,0,-12,0],
    #v[0,24,0,24,0,24,0,-12,0,-12,0,-12,0,-12,0,-12,0,-12],
    #v[24,0,24,0,24,0,-12,0,-12,0,-12,0,-12,0,-12,0,-12,0],
    #v[0,24,0,24,0,24,0,-12,0,-12,0,-12,0,-12,0,-12,0,-12],
    #v[24,0,24,0,24,0,-12,0,-12,0,-12,0,-12,0,-12,0,-12,0],
    #v[0,24,0,24,0,24,0,-12,0,-12,0,-12,0,-12,0,-12,0,-12],
    #v[-12,0,-12,0,-12,0,24,0,24,0,24,0,-12,0,-12,0,-12,0],
    #v[0,-12,0,-12,0,-12,0,24,0,24,0,24,0,-12,0,-12,0,-12],
    #v[-12,0,-12,0,-12,0,24,0,24,0,24,0,-12,0,-12,0,-12,0],
    #v[0,-12,0,-12,0,-12,0,24,0,24,0,24,0,-12,0,-12,0,-12],
    #v[-12,0,-12,0,-12,0,24,0,24,0,24,0,-12,0,-12,0,-12,0],
    #v[0,-12,0,-12,0,-12,0,24,0,24,0,24,0,-12,0,-12,0,-12],
    #v[-12,0,-12,0,-12,0,-12,0,-12,0,-12,0,24,0,24,0,24,0],
    #v[0,-12,0,-12,0,-12,0,-12,0,-12,0,-12,0,24,0,24,0,24],
    #v[-12,0,-12,0,-12,0,-12,0,-12,0,-12,0,24,0,24,0,24,0],
    #v[0,-12,0,-12,0,-12,0,-12,0,-12,0,-12,0,24,0,24,0,24],
    #v[-12,0,-12,0,-12,0,-12,0,-12,0,-12,0,24,0,24,0,24,0],
    #v[0,-12,0,-12,0,-12,0,-12,0,-12,0,-12,0,24,0,24,0,24]]

private def factorB : Vector (Vector ℤ 18) 18 :=
  #v[#v[84,0,-42,0,-42,0,-42,0,21,0,21,0,-42,0,21,0,21,0],
    #v[0,84,0,-42,0,-42,0,-42,0,21,0,21,0,-42,0,21,0,21],
    #v[-42,0,84,0,-42,0,21,0,-42,0,21,0,21,0,-42,0,21,0],
    #v[0,-42,0,84,0,-42,0,21,0,-42,0,21,0,21,0,-42,0,21],
    #v[-42,0,-42,0,84,0,21,0,21,0,-42,0,21,0,21,0,-42,0],
    #v[0,-42,0,-42,0,84,0,21,0,21,0,-42,0,21,0,21,0,-42],
    #v[-42,0,21,0,21,0,84,0,-42,0,-42,0,-42,0,21,0,21,0],
    #v[0,-42,0,21,0,21,0,84,0,-42,0,-42,0,-42,0,21,0,21],
    #v[21,0,-42,0,21,0,-42,0,84,0,-42,0,21,0,-42,0,21,0],
    #v[0,21,0,-42,0,21,0,-42,0,84,0,-42,0,21,0,-42,0,21],
    #v[21,0,21,0,-42,0,-42,0,-42,0,84,0,21,0,21,0,-42,0],
    #v[0,21,0,21,0,-42,0,-42,0,-42,0,84,0,21,0,21,0,-42],
    #v[-42,0,21,0,21,0,-42,0,21,0,21,0,84,0,-42,0,-42,0],
    #v[0,-42,0,21,0,21,0,-42,0,21,0,21,0,84,0,-42,0,-42],
    #v[21,0,-42,0,21,0,21,0,-42,0,21,0,-42,0,84,0,-42,0],
    #v[0,21,0,-42,0,21,0,21,0,-42,0,21,0,-42,0,84,0,-42],
    #v[21,0,21,0,-42,0,21,0,21,0,-42,0,-42,0,-42,0,84,0],
    #v[0,21,0,21,0,-42,0,21,0,21,0,-42,0,-42,0,-42,0,84]]

private def A : Matrix Half Half ℤ := fun i j => factorA[code i][code j]
private def B : Matrix Half Half ℤ := fun i j => factorB[code i][code j]

private theorem sos : 7 • (A.transpose * A) + 4 • (B.transpose * B) =
    6804 • (60 • (1 : Matrix Half Half ℤ) - 4 • gramMat - pMat) := by
  decide +kernel

theorem joint : ((((60:ℝ):ℂ) • (1 : Matrix Half Half ℂ)) - ((4:ℂ) • toC gramMat) - toC pMat).PosSemidef := by
  have h := congrArg toC sos
  rw [toC_add,toC_nsmul,toC_nsmul,toC_mul,toC_mul,←toC_conjTranspose,←toC_conjTranspose,
    toC_nsmul,toC_sub,toC_sub,toC_nsmul,toC_one,toC_nsmul] at h
  have hsum := ((Matrix.posSemidef_conjTranspose_mul_self (toC A)).smul
    ((RCLike.ofReal_nonneg (K:=ℂ)).mpr (by norm_num : (0:ℝ) ≤ 7))).add
    ((Matrix.posSemidef_conjTranspose_mul_self (toC B)).smul
      ((RCLike.ofReal_nonneg (K:=ℂ)).mpr (by norm_num : (0:ℝ) ≤ 4)))
  push_cast at h hsum
  rw [h] at hsum
  have h2 := hsum.smul ((RCLike.ofReal_nonneg (K:=ℂ)).mpr (by norm_num : (0:ℝ) ≤ 1/6804))
  rw [smul_smul] at h2
  convert h2 using 2
  push_cast
  norm_num

noncomputable abbrev k : ℝ := 560504/100000
noncomputable abbrev a : ℝ := 34641/10000

theorem schur (σ : ℂ) (hσ : σ=Complex.I ∨ σ= -Complex.I) :
    ((((k^2:ℝ):ℂ) • (1 : Matrix Half Half ℂ)) - Matrix.of (fun i j => (gram i j:ℂ)) +
      ((k:ℂ)*σ) • toC Dfull).PosSemidef := by
  have hG : Matrix.of (fun i j => (gram i j:ℂ)) = toC gramMat := by
    ext i j
    simp only [toC,map_apply,of_apply,gram_eq,gramMat,eq_intCast]
  let Y := σ • toC Dfull
  have hY : Y.IsHermitian := sigmaD_hermitian σ hσ
  have hσ2 : σ*σ = -1 := by rcases hσ with rfl | rfl <;> simp [Complex.I_mul_I]
  have hYY : Y*Y = toC pMat := by
    have h := congrArg toC Dfull_sq
    rw [toC_mul,toC_neg] at h
    dsimp only [Y]
    rw [smul_mul_smul_comm,hσ2,h,neg_one_smul,neg_neg]
  let Z := Y+(a:ℂ) • (1 : Matrix Half Half ℂ)
  have hZ : Zᴴ=Z := by
    dsimp only [Z]
    rw [conjTranspose_add,hY.eq,conjTranspose_smul,conjTranspose_one,RCLike.star_def,Complex.conj_ofReal]
  have hZZ : Zᴴ*Z = toC pMat + ((2*a:ℝ):ℂ) • Y + ((a^2:ℝ):ℂ) • (1 : Matrix Half Half ℂ) := by
    rw [hZ]
    dsimp only [Z]
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,hYY,Matrix.mul_smul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.one_mul,smul_mul_smul_comm,Matrix.one_mul]
    push_cast
    module
  have h₁ := joint.smul ((RCLike.ofReal_nonneg (K:=ℂ)).mpr (by norm_num : (0:ℝ) ≤ 1/4))
  have h₂ := (Matrix.posSemidef_conjTranspose_mul_self Z).smul
    ((RCLike.ofReal_nonneg (K:=ℂ)).mpr (by norm_num [k,a] : (0:ℝ) ≤ k/(2*a)))
  have h₃ := pMat_le_12.smul ((RCLike.ofReal_nonneg (K:=ℂ)).mpr (by norm_num [k,a] : (0:ℝ) ≤ k/(2*a)-1/4))
  have h₄ := (Matrix.PosSemidef.one (n:=Half) (R:=ℂ)).smul
    ((RCLike.ofReal_nonneg (K:=ℂ)).mpr (by norm_num [k,a] : (0:ℝ) ≤ k^2-12-k*(a+12/a)/2))
  rw [hZZ] at h₂
  rw [hG]
  convert (((h₁.add h₂).add h₃).add h₄) using 1
  dsimp only [Y,k,a]
  push_cast
  module

private theorem gates (σ : ℂ) (hσ : σ = Complex.I ∨ σ = -Complex.I) :
    (((k : ℝ) : ℂ) • (1 : Matrix (Half ⊕ {S // S ∈ supports}) (Half ⊕ {S // S ∈ supports}) ℂ) -
        fromBlocks (σ • toC Dfull) starBfull starBfullᴴ 0).PosSemidef ∧
      (((k : ℝ) : ℂ) • (1 : Matrix (Half ⊕ {S // S ∈ supports}) (Half ⊕ {S // S ∈ supports}) ℂ) +
        fromBlocks (σ • toC Dfull) starBfull starBfullᴴ 0).PosSemidef := by
  have hσ' : -σ = Complex.I ∨ -σ = -Complex.I := by
    rcases hσ with h | h <;> rw [h]
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)
  refine gates_of_tests (σ • toC Dfull) starBfull (k := k) (by norm_num [k]) ?_ ?_
  · convert schur (-σ) hσ' using 1
    rw [full_gram]
    push_cast
    module
  · convert schur σ hσ using 1
    rw [full_gram]
    push_cast
    module


theorem norm (σ : ℂ) (hσ : σ = Complex.I ∨ σ = -Complex.I) :
    SpectralC.NormLe (fun i j => fromBlocks (σ • toC Dfull) starBfull starBfullᴴ 0 i j) (560504/100000) := by
  have hH : (fromBlocks (σ • toC Dfull) starBfull starBfullᴴ 0).IsHermitian :=
    IsHermitian.fromBlocks (sigmaD_hermitian σ hσ) (by simp) isHermitian_zero
  obtain ⟨hm, hp⟩ := gates σ hσ
  exact normLe_of_gates _ hH (by norm_num [k]) hm hp


end Sarkozy.RecordInduction.UpperPrime.EL.MatrixCertificate
