module

public import Supplement.SelectedUpperDoubleChamberMatrixData

/-! Identify the finite coefficient matrix of the physical EL21 and FL21 layer cuts with
the integer matrix certified in the eighteen-site chart. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber.Frame

open Finset Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.PartVLaws.FieldGraphs Sarkozy.SpectralC
  Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.UpperReference.Observed
open scoped BigOperators ComplexConjugate Matrix ComplexOrder

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

variable (c : Kind) (p : ℕ) [Fact p.Prime]

noncomputable abbrev Dmat := SignedGram.castMatrix (d₀ c)
noncomputable abbrev Gmat := SignedGram.castMatrix (g₀ c)

private theorem signed_hermitian (σ : ℂ) (hσ : σ=Complex.I ∨ σ= -Complex.I) : (σ • Dmat c).IsHermitian := by
  cases c with
  | el => exact EL21Signed.hermitian σ hσ
  | fl => exact FL21Signed.hermitian σ hσ

private theorem signed_test (σ : ℂ) (hσ : σ=Complex.I ∨ σ= -Complex.I) :
    (((((rawPrice c:ℝ)^2):ℂ) • (1 : Matrix (Fin 18) (Fin 18) ℂ)) - Gmat c + ((rawPrice c:ℝ):ℂ) • (σ • Dmat c)).PosSemidef := by
  cases c with
  | el => simpa only [rawPrice,Rat.cast_div,Rat.cast_ofNat,Gmat,Dmat,g₀,d₀,EL21Signed.G,EL21Signed.D,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_ofNat] using EL21Signed.test σ hσ
  | fl => simpa only [rawPrice,Rat.cast_div,Rat.cast_ofNat,Gmat,Dmat,g₀,d₀,FL21Signed.G,FL21Signed.D,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_ofNat] using FL21Signed.test σ hσ

private theorem gram_matrix : (B c)*(B c)ᴴ = (Gmat c) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,B,star_intCast,Gmat,SignedGram.castMatrix]
  norm_cast
  rw [sum_coe_sort (pairs c) (fun S => (coef c) (dec i) S*(coef c) (dec j) S),←(gram_value c)]
  symm
  apply sum_subset
  · intro S h
    obtain ⟨hS,hcard⟩ := mem_filter.mp h
    have hd := (mem_powerset.mp hS).trans inter_subset_left
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨dec i,mem_univ _,mem_powerset.mpr hd⟩,hcard⟩
  · intro S hS h
    by_contra hn
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
    have hsub (k : Site) (hk : (coef c) k S ≠ 0) : S ⊆ (nb c) k := by
      by_contra hbad
      exact hk (by simp [coef,hbad])
    exact h (mem_filter.mpr ⟨mem_powerset.mpr (subset_inter (hsub _ ha) (hsub _ hb)),(mem_filter.mp hS).2⟩)

private theorem signed_norm : NormLe (fun i j => Matrix.fromBlocks (Complex.I • (Dmat c)) (B c) (B c)ᴴ 0 i j) (rawPrice c:ℝ) := by
  let : DecidableEq (pairs c) := Classical.decEq _
  let k := (rawPrice c:ℝ)
  have hh : (Matrix.fromBlocks (Complex.I • (Dmat c)) (B c) (B c)ᴴ 0).IsHermitian :=
    Matrix.IsHermitian.fromBlocks (signed_hermitian c _ (Or.inl rfl)) (by simp) Matrix.isHermitian_zero
  have gates := gates_of_tests (Complex.I • (Dmat c)) (B c) (k:=k) (by cases c <;> norm_num [k,rawPrice])
  rw [(gram_matrix c)] at gates
  have hneg := signed_test c (-Complex.I) (Or.inr rfl)
  have hp := signed_test c Complex.I (Or.inl rfl)
  have hs : ((((k^2:ℝ):ℂ) • (1 : Matrix (Fin 18) (Fin 18) ℂ)) - (Gmat c) - (k:ℂ) • (Complex.I • (Dmat c))).PosSemidef := by
    convert hneg using 1
    simp only [k,Complex.ofReal_pow,neg_smul,smul_neg,sub_eq_add_neg]
  obtain ⟨h₁,h₂⟩ := gates hs (by simpa only [k,Complex.ofReal_pow] using hp)
  exact normLe_of_gates _ hh (by cases c <;> norm_num [k,rawPrice]) h₁ h₂

private theorem entries (hp3 : p%4=3) (i j : (Index c)) :
    matI (starM0 ((left c) p) ((right c) p) (pairs c)) (starM1 ((sign c) p) (pairs c)) i j =
      Matrix.fromBlocks (Complex.I • (Dmat c)) (B c) (B c)ᴴ 0 ((chart c) i) ((chart c) j) := by
  rcases i with i|S <;> rcases j with j|T
  · change 0+Complex.I*((sign c) p i j:ℂ) = Complex.I*((d₀ c) (enc i) (enc j):ℂ)
    rw [(sign_int c) p hp3,(site_sign c)]
    simp
  · change (((-1)^T.val.card*(left c) p i T.val:ℝ):ℂ)+Complex.I*0 = ((coef c) (dec (enc i)) T:ℂ)
    rw [show dec (enc i)=i from siteEquiv.left_inv i,←(left_int c)]
    simp only [left,(sign_int c) p hp3]
    push_cast
    split <;> simp [*]
  · change (((right c) p S.val j:ℝ):ℂ)+Complex.I*0 = conj ((coef c) (dec (enc j)) S:ℂ)
    rw [show dec (enc j)=j from siteEquiv.left_inv j]
    simp only [right,coef,(sign_int c) p hp3,map_intCast]
    push_cast
    split <;> simp [*]
  · change (0:ℂ)+Complex.I*0=0
    simp

theorem matrix_norm (hp3 : p%4=3) :
    NormLe (matI (starM0 ((left c) p) ((right c) p) (pairs c)) (starM1 ((sign c) p) (pairs c))) (rawPrice c:ℝ) := by
  let e := (chart c)
  let M := Matrix.fromBlocks (Complex.I • (Dmat c)) (B c) (B c)ᴴ 0
  intro y x
  have h := (signed_norm c) (y ∘ e.symm) (x ∘ e.symm)
  have hf : bform M (y ∘ e.symm) (x ∘ e.symm) =
      bform (matI (starM0 ((left c) p) ((right c) p) (pairs c)) (starM1 ((sign c) p) (pairs c))) y x := by
    unfold bform
    rw [←e.sum_comp]
    apply sum_congr rfl
    intro i _
    rw [←e.sum_comp]
    apply sum_congr rfl
    intro j _
    simp only [Function.comp_apply,Equiv.symm_apply_apply,(entries c) p hp3,M,e]
  have hn (z : (Index c) → ℂ) : vnorm (z ∘ e.symm) = vnorm z := by
    have hsum := (e.sum_comp (fun i => ‖z (e.symm i)‖^2)).symm
    simpa only [vnorm,Function.comp_apply,Equiv.symm_apply_apply] using congrArg Real.sqrt hsum
  rw [←hf,←hn y,←hn x]
  exact h

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber.Frame
