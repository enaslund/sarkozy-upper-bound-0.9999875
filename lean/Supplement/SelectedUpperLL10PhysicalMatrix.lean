module

public import Supplement.SelectedUpperLL10MatrixData

/-! Identify the 582-feature coefficient matrix of the physical LL10 layer cut with
the integer matrix certified in the eighteen-site chart. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.LL10.Frame

open Finset Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.PartVLaws.FieldGraphs Sarkozy.SpectralC
  Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.UpperReference.Observed
open scoped BigOperators ComplexConjugate Matrix ComplexOrder

set_option synthInstance.maxSize 8192
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

variable (p : ℕ) [Fact p.Prime]

private theorem mem_pairs {S : Finset Site} (i : Site) (hs : S ⊆ nb i) (hc : 2 ≤ S.card) : S ∈ pairs :=
  mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,mem_powerset.mpr hs⟩,hc⟩

private theorem pair_card {S : Finset Site} (h : S ∈ pairs) : 2 ≤ S.card :=
  (pair_size ⟨S,h⟩).1

private theorem filtered_powerset {U : Type*} [DecidableEq U] (N S : Finset U) :
    S ∈ N.powerset.filter (fun T => 2 ≤ T.card) ↔ S ⊆ N ∧ 2 ≤ S.card := by simp

private theorem inside_mem (i j : Signed.V) (S : Finset Site) :
    S ∈ inside i j ↔ S ⊆ nb (dec i) ∩ nb (dec j) ∧ 2 ≤ S.card :=
  filtered_powerset _ _

private theorem nonzero_coef (k : Site) (S : Finset Site) (h : coef k S ≠ 0) : S ⊆ nb k := by
  by_contra hbad
  exact h (ite_eq_right hbad)

private theorem gram_matrix : B*Bᴴ = Signed.G := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,B,star_intCast,Signed.G,SignedGram.castMatrix]
  norm_cast
  rw [sum_coe_sort pairs (fun S => coef (dec i) S*coef (dec j) S),←gram_value]
  symm
  apply sum_subset
  · intro S h
    obtain ⟨hS,hcard⟩ := (inside_mem i j S).mp h
    exact mem_pairs (dec i) (hS.trans inter_subset_left) hcard
  · intro S hS h
    by_contra hn
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
    exact h ((inside_mem i j S).mpr ⟨subset_inter (nonzero_coef _ _ ha) (nonzero_coef _ _ hb),pair_card hS⟩)

private theorem signed_norm : NormLe (fun i j => Matrix.fromBlocks (Complex.I • Signed.D) B Bᴴ 0 i j) (979/100) := by
  let : DecidableEq pairs := Classical.decEq _
  let k := (979/100:ℝ)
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

end Sarkozy.RecordInduction.UpperPrime.LL10.Frame
