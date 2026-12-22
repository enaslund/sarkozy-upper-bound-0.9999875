module

public import Supplement.SelectedUpperRootFrameTests

/-! Restrict the signed root star matrix to the supports carried by a physical
cross-edge neighbourhood. All columns removed by this restriction vanish. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame

open Finset Matrix Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Sarkozy.UpperReference.Observed
  Sarkozy.SpectralD.Root
open scoped Matrix ComplexOrder

variable {U : Type*} [Fintype U] [DecidableEq U]

def neighbourhood (d : U → U → ℤ) (j : U) : Finset U := univ.filter (fun i => d i j ≠ 0)
def retained (d : U → U → ℤ) : Finset (Finset U) :=
  (univ.biUnion (fun i => (neighbourhood d i).powerset)).filter (fun S => 2 ≤ S.card)
noncomputable def sparseB (d : U → U → ℤ) : Matrix U (retained d) ℂ :=
  fun i S => ((∏ t ∈ S.val,d t i : ℤ):ℂ)
noncomputable def sparseMatrix (d : U → U → ℤ) :=
  Matrix.fromBlocks (Complex.I • SignedGram.castMatrix d) (sparseB d) (sparseB d)ᴴ 0

theorem sparse_gram (d : U → U → ℤ) : sparseB d*(sparseB d)ᴴ=SignedGram.castMatrix (SignedGram.supportGram d) := by
  rw [←SignedGram.matrix_gram]
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,sparseB,SignedGram.supportMatrix,star_intCast]
  norm_cast
  let F := fun S : Finset U => (∏ t ∈ S,d t i)*∏ t ∈ S,d t j
  rw [sum_coe_sort (retained d) F,sum_coe_sort (supports U) F]
  apply sum_subset (fun S h => mem_supports.mpr (mem_filter.mp h).2)
  intro S hS h
  by_contra hn
  have hprod := (mul_ne_zero_iff.mp hn).1
  have hs : S ⊆ neighbourhood d i := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _,fun hz => hprod (prod_eq_zero hv hz)⟩
  exact h (mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,mem_powerset.mpr hs⟩,mem_supports.mp hS⟩)

private theorem sparse_norm (d : U → U → ℤ) (k : ℝ) (hk : 0 < k) (hd : ∀ i j,d j i = -d i j)
    (test : ∀ σ : ℂ, (σ=Complex.I ∨ σ= -Complex.I) →
      ((((k^2:ℝ):ℂ) • (1 : Matrix U U ℂ))-SignedGram.castMatrix (SignedGram.supportGram d)
        +(k:ℂ) • (σ • SignedGram.castMatrix d)).PosSemidef) :
    NormLe (fun i j => sparseMatrix d i j) k := by
  have hs : (sparseMatrix d).IsHermitian := Matrix.IsHermitian.fromBlocks
    (SignedGram.hermitian d hd _ (Or.inl rfl)) (by simp) Matrix.isHermitian_zero
  have gates := gates_of_tests (Complex.I • SignedGram.castMatrix d) (sparseB d) hk
  rw [sparse_gram] at gates
  have hneg := test (-Complex.I) (Or.inr rfl)
  have hpos := test Complex.I (Or.inl rfl)
  have hminus : ((((k^2:ℝ):ℂ) • (1 : Matrix U U ℂ))-SignedGram.castMatrix (SignedGram.supportGram d)
      -(k:ℂ) • (Complex.I • SignedGram.castMatrix d)).PosSemidef := by
    convert hneg using 1
    simp only [Complex.ofReal_pow,neg_smul,smul_neg,sub_eq_add_neg]
  obtain ⟨h₁,h₂⟩ := gates hminus (by simpa only [Complex.ofReal_pow] using hpos)
  exact normLe_of_gates _ hs hk.le h₁ h₂

/-- The retained chamber star matrix in the physical numbering of LL20. -/
theorem LL20_sparse_norm : NormLe (fun i j => sparseMatrix LL20.d i j) (941/10) :=
  sparse_norm _ _ (by norm_num) LL20.antisymm (fun σ hσ => by simpa only [Complex.ofReal_pow] using LL20.test σ hσ)

/-- The retained layer star matrix in the physical numbering of LL22. -/
theorem LL22_sparse_norm : NormLe (fun i j => sparseMatrix LL22.d i j) (347/10) :=
  sparse_norm _ _ (by norm_num) LL22.antisymm (fun σ hσ => by simpa only [Complex.ofReal_pow] using LL22.test σ hσ)

theorem LL20_physical_sparse_norm :
    NormLe (fun i j => sparseMatrix SpectralD.Root.LL20.sgn i j) (941/10) :=
  sparse_norm _ _ (by norm_num) SpectralD.Root.LL20.sgn_antisymm
    (reindex_test LL20_chart _ _ LL20_physical_sign _ (fun σ hσ => by simpa only [Complex.ofReal_pow] using LL20.test σ hσ))

theorem LL22_physical_sparse_norm :
    NormLe (fun i j => sparseMatrix SpectralD.Root.LL22.sgn i j) (347/10) :=
  sparse_norm _ _ (by norm_num) SpectralD.Root.LL22.sgn_antisymm
    (reindex_test LL22_chart _ _ LL22_physical_sign _ (fun σ hσ => by simpa only [Complex.ofReal_pow] using LL22.test σ hσ))

end Sarkozy.RecordInduction.UpperPrime.RootFrame
