module

public import Supplement.SelectedUpperFLMatrixData

/-! Identify the 348-feature coefficient matrix of the physical FL22 layer cut with
the integer matrix certified in the eighteen-site chart. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.FL.Frame

open Finset Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.PartVLaws.FieldGraphs Sarkozy.SpectralC
  Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.UpperReference.Observed
open scoped BigOperators ComplexConjugate Matrix ComplexOrder

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

variable (p : ℕ) [Fact p.Prime]

private theorem gram_matrix : B*Bᴴ = Signed.G := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,B,star_intCast,Signed.G]
  norm_cast
  rw [sum_coe_sort pairs (fun S => coef (dec i) S*coef (dec j) S),←gram_value]
  symm
  apply sum_subset
  · intro S h
    obtain ⟨hS,hcard⟩ := mem_filter.mp h
    have hd := (mem_powerset.mp hS).trans inter_subset_left
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨dec i,mem_univ _,mem_powerset.mpr hd⟩,hcard⟩
  · intro S hS h
    by_contra hn
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
    have hsub (k : Site) (hk : coef k S ≠ 0) : S ⊆ nb k := by
      by_contra hbad
      exact hk (by simp [coef,hbad])
    exact h (mem_filter.mpr ⟨mem_powerset.mpr (subset_inter (hsub _ ha) (hsub _ hb)),(mem_filter.mp hS).2⟩)

private theorem signed_norm : NormLe (fun i j => Matrix.fromBlocks (Complex.I • Signed.D) B Bᴴ 0 i j) (137/20) := by
  let : DecidableEq pairs := Classical.decEq _
  let k := (137/20:ℝ)
  have hh : (Matrix.fromBlocks (Complex.I • Signed.D) B Bᴴ 0).IsHermitian :=
    Matrix.IsHermitian.fromBlocks (Signed.hermitian _ (Or.inl rfl)) (by simp) Matrix.isHermitian_zero
  have gates := gates_of_tests (Complex.I • Signed.D) B (k:=k) (by norm_num [k])
  rw [gram_matrix] at gates
  have hneg := Signed.test (-Complex.I) (Or.inr rfl)
  have hp := Signed.test Complex.I (Or.inl rfl)
  have hs : ((((k^2:ℝ):ℂ) • (1 : Matrix Signed.V Signed.V ℂ)) - Signed.G - (k:ℂ) • (Complex.I • Signed.D)).PosSemidef := by
    convert hneg using 1
    simp only [k,Complex.ofReal_pow,neg_smul,smul_neg,sub_eq_add_neg]
  obtain ⟨h₁,h₂⟩ := gates hs (by simpa only [k,Complex.ofReal_pow] using hp)
  exact normLe_of_gates _ hh (by norm_num [k]) h₁ h₂

private theorem entries (hp3 : p%4=3) (i j : Index) :
    matI (starM0 (left p) (right p) pairs) (starM1 (sign p) pairs) i j =
      Matrix.fromBlocks (Complex.I • Signed.D) B Bᴴ 0 (chart i) (chart j) := by
  rcases i with i|S <;> rcases j with j|T
  · change 0+Complex.I*(sign p i j:ℂ) = Complex.I*(Signed.d (enc i) (enc j):ℂ)
    rw [sign_int p hp3,site_sign]
    simp
  · change (((-1)^T.val.card*left p i T.val:ℝ):ℂ)+Complex.I*0 = (coef (dec (enc i)) T:ℂ)
    rw [show dec (enc i)=i from siteEquiv.left_inv i,←left_int]
    simp only [left,sign_int p hp3]
    push_cast
    split <;> simp [*]
  · change ((right p S.val j:ℝ):ℂ)+Complex.I*0 = conj (coef (dec (enc j)) S:ℂ)
    rw [show dec (enc j)=j from siteEquiv.left_inv j]
    simp only [right,coef,sign_int p hp3,map_intCast]
    push_cast
    split <;> simp [*]
  · change (0:ℂ)+Complex.I*0=0
    simp

theorem matrix_norm (hp3 : p%4=3) :
    NormLe (matI (starM0 (left p) (right p) pairs) (starM1 (sign p) pairs)) (rawPrice:ℝ) := by
  let e := chart
  let M := Matrix.fromBlocks (Complex.I • Signed.D) B Bᴴ 0
  intro y x
  have h := signed_norm (y ∘ e.symm) (x ∘ e.symm)
  have hf : bform M (y ∘ e.symm) (x ∘ e.symm) =
      bform (matI (starM0 (left p) (right p) pairs) (starM1 (sign p) pairs)) y x := by
    unfold bform
    rw [←e.sum_comp]
    apply sum_congr rfl
    intro i _
    rw [←e.sum_comp]
    apply sum_congr rfl
    intro j _
    simp only [Function.comp_apply,Equiv.symm_apply_apply,entries p hp3,M,e]
  have hn (z : Index → ℂ) : vnorm (z ∘ e.symm) = vnorm z := by
    have hsum := (e.sum_comp (fun i => ‖z (e.symm i)‖^2)).symm
    simpa only [vnorm,Function.comp_apply,Equiv.symm_apply_apply] using congrArg Real.sqrt hsum
  rw [←hf,←hn y,←hn x]
  simpa [rawPrice] using h

end Sarkozy.RecordInduction.UpperPrime.FL.Frame
