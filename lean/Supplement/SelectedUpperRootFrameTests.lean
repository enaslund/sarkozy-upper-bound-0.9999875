module

public import Supplement.SelectedUpperLL20Signed
public import Supplement.SelectedUpperLL22Signed
public import Sarkozy.UpperCapsPaper.StarPivotPhysical

/-! The signed finite star matrices for the physical LL20 and LL22 cuts. The
columns include every nonsingleton support, with zeros on impossible supports. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame

open Finset Matrix Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Sarkozy.UpperReference.Observed
  Sarkozy.SpectralD.Root Sarkozy.UpperCapsPaper.StarPivot
open scoped Matrix ComplexOrder

attribute [local irreducible] Sarkozy.SpectralD.StarMatrix.supports

variable {U : Type*} [Fintype U] [DecidableEq U]

noncomputable def fullMatrix (d : U → U → ℤ) :=
  Matrix.fromBlocks (Complex.I • SignedGram.castMatrix d) (SignedGram.supportMatrix d) (SignedGram.supportMatrix d)ᴴ 0

private theorem matrix_norm (d : U → U → ℤ) (k : ℝ) (hk : 0 < k) (hd : ∀ i j,d j i = -d i j)
    (test : ∀ σ : ℂ, (σ=Complex.I ∨ σ= -Complex.I) →
      ((((k^2:ℝ):ℂ) • (1 : Matrix U U ℂ))-SignedGram.castMatrix (SignedGram.supportGram d)
        +(k:ℂ) • (σ • SignedGram.castMatrix d)).PosSemidef) :
    NormLe (fun i j => fullMatrix d i j) k := by
  have hs : (fullMatrix d).IsHermitian := Matrix.IsHermitian.fromBlocks
    (SignedGram.hermitian d hd _ (Or.inl rfl)) (by simp) Matrix.isHermitian_zero
  have gates := gates_of_tests (Complex.I • SignedGram.castMatrix d) (SignedGram.supportMatrix d) hk
  rw [SignedGram.matrix_gram] at gates
  have hneg := test (-Complex.I) (Or.inr rfl)
  have hpos := test Complex.I (Or.inl rfl)
  have hminus : ((((k^2:ℝ):ℂ) • (1 : Matrix U U ℂ))-SignedGram.castMatrix (SignedGram.supportGram d)
      -(k:ℂ) • (Complex.I • SignedGram.castMatrix d)).PosSemidef := by
    convert hneg using 1
    simp only [Complex.ofReal_pow,neg_smul,smul_neg,sub_eq_add_neg]
  obtain ⟨h₁,h₂⟩ := gates hminus (by simpa only [Complex.ofReal_pow] using hpos)
  exact normLe_of_gates _ hs hk.le h₁ h₂

theorem LL20_norm : NormLe (fun i j => fullMatrix LL20.d i j) (941/10) :=
  matrix_norm _ _ (by norm_num) LL20.antisymm (fun σ hσ => by simpa only [Complex.ofReal_pow] using LL20.test σ hσ)

theorem LL22_norm : NormLe (fun i j => fullMatrix LL22.d i j) (347/10) :=
  matrix_norm _ _ (by norm_num) LL22.antisymm (fun σ hσ => by simpa only [Complex.ofReal_pow] using LL22.test σ hσ)

theorem LL20_site_code (v : SpectralD.Root.LL20.cut.Half) : slotCode v.1 < 36 := by revert v; decide +kernel
theorem LL22_site_code (v : SpectralD.Root.LL22.cut.Half) : slotCode v.1/2 < 36 := by revert v; decide +kernel

def LL20_chart : SpectralD.Root.LL20.cut.Half ≃ Fin 36 where
  toFun v := ⟨slotCode v.1,LL20_site_code v⟩
  invFun i := LL20_vertex i
  left_inv := by change ∀ v,LL20_vertex (slotCode v.1)=v; decide +kernel
  right_inv := by intro i; apply Fin.ext; revert i; decide +kernel

def LL22_chart : SpectralD.Root.LL22.cut.Half ≃ Fin 36 where
  toFun v := ⟨slotCode v.1/2,LL22_site_code v⟩
  invFun i := LL22_vertex i
  left_inv := by change ∀ v,LL22_vertex (slotCode v.1/2)=v; decide +kernel
  right_inv := by intro i; apply Fin.ext; revert i; decide +kernel

theorem LL20_physical_sign (i j : SpectralD.Root.LL20.cut.Half) :
    SpectralD.Root.LL20.sgn i j = LL20.d (LL20_chart i) (LL20_chart j) := LL20_sgn_table i j

theorem LL22_physical_sign (i j : SpectralD.Root.LL22.cut.Half) :
    SpectralD.Root.LL22.sgn i j = LL22.d (LL22_chart i) (LL22_chart j) := LL22_sgn_table i j

theorem reindex_test {V : Type*} [Fintype V] [DecidableEq V]
    (e : U ≃ V) (d : U → U → ℤ) (d' : V → V → ℤ)
    (he : ∀ i j, d i j=d' (e i) (e j)) (k : ℝ)
    (ht : ∀ σ : ℂ, (σ=Complex.I ∨ σ= -Complex.I) →
      ((((k^2:ℝ):ℂ) • (1 : Matrix V V ℂ))-SignedGram.castMatrix (SignedGram.supportGram d')
        +(k:ℂ) • (σ • SignedGram.castMatrix d')).PosSemidef) :
    ∀ σ : ℂ, (σ=Complex.I ∨ σ= -Complex.I) →
      ((((k^2:ℝ):ℂ) • (1 : Matrix U U ℂ))-SignedGram.castMatrix (SignedGram.supportGram d)
        +(k:ℂ) • (σ • SignedGram.castMatrix d)).PosSemidef := by
  have hgram (i j : U) : SignedGram.supportGram d i j = SignedGram.supportGram d' (e i) (e j) := by
    unfold SignedGram.supportGram
    simp_rw [he]
    rw [e.prod_comp (fun t => 1+d' t (e i)*d' t (e j)), e.sum_comp (fun t => d' t (e i)*d' t (e j))]
  intro σ hσ
  have h := (ht σ hσ).submatrix e
  convert h using 1
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,e.injective.eq_iff,SignedGram.castMatrix,hgram,he]

private theorem reindex_norm {V : Type*} [Fintype V] [DecidableEq V]
    (e : U ≃ V) (d : U → U → ℤ) (d' : V → V → ℤ)
    (he : ∀ i j, d i j=d' (e i) (e j)) (k : ℝ) (hk : 0<k)
    (hd : ∀ i j,d' j i = -d' i j)
    (ht : ∀ σ : ℂ, (σ=Complex.I ∨ σ= -Complex.I) →
      ((((k^2:ℝ):ℂ) • (1 : Matrix V V ℂ))-SignedGram.castMatrix (SignedGram.supportGram d')
        +(k:ℂ) • (σ • SignedGram.castMatrix d')).PosSemidef) :
    NormLe (fun i j => fullMatrix d i j) k := by
  refine matrix_norm d k hk (fun i j => by rw [he,he,hd]) ?_
  exact reindex_test e d d' he k ht

/-- The physical LL20 matrix on its actual half-sites and all nonsingleton supports. -/
theorem LL20_physical_norm : NormLe (fun i j => fullMatrix SpectralD.Root.LL20.sgn i j) (941/10) :=
  reindex_norm LL20_chart _ _ LL20_physical_sign _ (by norm_num) LL20.antisymm (fun σ hσ => by simpa only [Complex.ofReal_pow] using LL20.test σ hσ)

/-- The physical LL22 matrix on its actual half-sites and all nonsingleton supports. -/
theorem LL22_physical_norm : NormLe (fun i j => fullMatrix SpectralD.Root.LL22.sgn i j) (347/10) :=
  reindex_norm LL22_chart _ _ LL22_physical_sign _ (by norm_num) LL22.antisymm (fun σ hσ => by simpa only [Complex.ofReal_pow] using LL22.test σ hσ)

end Sarkozy.RecordInduction.UpperPrime.RootFrame
