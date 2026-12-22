module

public import Supplement.SelectedUpperRootFrameGeometry
public import Sarkozy.SpectralD.StarMatrixFeatures
public import Sarkozy.SpectralD.RootModelH

/-! The matrix of the quadratic-character expansion at a class-three prime
agrees entry by entry with the signed physical matrix. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame

open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.Labellings
open scoped BigOperators Matrix ComplexConjugate

variable (c : Cut) (p : ℕ) [Fact p.Prime]

noncomputable def sign (i j : Site c) : ℝ := chiRe (Spectral.sgnF (p:=p) (physical c) i j)
noncomputable def left (i : Site c) (S : Finset (Site c)) : ℝ :=
  if S ⊆ (physical c).Nset i then ∏ j ∈ S, sign c p i j else 0
noncomputable def right (S : Finset (Site c)) (j : Site c) : ℝ :=
  if S ⊆ (physical c).Nset j then ∏ i ∈ S, sign c p i j else 0

theorem sign_int (hp3 : p%4=3) (i j : Site c) : sign c p i j = ((physical c).sgn i j:ℝ) :=
  Root.chi_int hp3 _ (Root.sgn_cases (physical c) i j)

theorem sign_zero {i j : Site c} (h : i ∉ (physical c).Nset j) : sign c p i j=0 := by
  have hz : (physical c).sgn i j=0 := by
    simpa only [Cuts.SpecData.Nset,mem_filter,mem_univ,true_and,not_not] using h
  simp [sign,chiRe,Spectral.sgnF,hz]

private theorem absent (S : Finset (Site c)) (j : Site c) (hs : ¬S ⊆ (physical c).Nset j) :
    ∏ i ∈ S, (physical c).sgn i j = 0 := by
  obtain ⟨i,hi,hn⟩ := not_subset.mp hs
  apply prod_eq_zero hi
  simpa only [Cuts.SpecData.Nset,mem_filter,mem_univ,true_and,not_not] using hn

theorem left_int (hp3 : p%4=3) (i : Site c) (S : Finset (Site c)) :
    (-1:ℝ)^S.card*left c p i S = (∏ j ∈ S,(physical c).sgn j i:ℤ) := by
  unfold left
  simp_rw [sign_int c p hp3]
  push_cast
  split_ifs with hs
  · rw [←prod_const (s:=S) (-1:ℝ),←prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    rw [neg_one_mul,←Int.cast_neg,(physical c).sgn_antisymm]
    simp
  · rw [mul_zero]
    exact_mod_cast (absent c S i hs).symm

theorem right_int (hp3 : p%4=3) (j : Site c) (S : Finset (Site c)) :
    right c p S j = (∏ i ∈ S,(physical c).sgn i j:ℤ) := by
  unfold right
  simp_rw [sign_int c p hp3]
  split_ifs with hs
  · push_cast; rfl
  · rw [absent c S j hs,Int.cast_zero]

private theorem entries (hp3 : p%4=3) (i j : Index c) :
    matI (starM0 (left c p) (right c p) (pairs c)) (starM1 (sign c p) (pairs c)) i j =
    sparseMatrix (physical c).sgn i j := by
  rcases i with i|S <;> rcases j with j|T
  · change 0+Complex.I*(sign c p i j:ℂ) = Complex.I*((physical c).sgn i j:ℂ)
    rw [sign_int c p hp3]
    simp
  · change (((-1)^T.val.card*left c p i T.val:ℝ):ℂ)+Complex.I*0 = ((∏ j ∈ T.val,(physical c).sgn j i:ℤ):ℂ)
    rw [left_int c p hp3]
    simp
  · change ((right c p S.val j:ℝ):ℂ)+Complex.I*0 = conj ((∏ i ∈ S.val,(physical c).sgn i j:ℤ):ℂ)
    rw [right_int c p hp3]
    simp
  · change (0:ℂ)+Complex.I*0=0
    simp

theorem matrix_form_bound (hp3 : p%4=3) :
    NormLe (matI (starM0 (left c p) (right c p) (pairs c)) (starM1 (sign c p) (pairs c))) (rawPrice c:ℝ) := by
  rw [show matI (starM0 (left c p) (right c p) (pairs c)) (starM1 (sign c p) (pairs c)) =
    fun i j => sparseMatrix (physical c).sgn i j from funext fun i => funext fun j => entries c p hp3 i j]
  cases c with
  | chamber =>
    rw [show (rawPrice .chamber:ℝ)=941/10 by norm_num [rawPrice]]
    exact LL20_physical_sparse_norm
  | layer =>
    rw [show (rawPrice .layer:ℝ)=347/10 by norm_num [rawPrice]]
    exact LL22_physical_sparse_norm

end Sarkozy.RecordInduction.UpperPrime.RootFrame
