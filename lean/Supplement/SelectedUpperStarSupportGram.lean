module

public import Supplement.SelectedUpperSignedGram
public import Sarkozy.SpectralD.StarMatrixExpansion

/-! All nonsingleton products in a star Gram entry, expressed as a product over
sites. This avoids enumerating the powerset of a thirty-six-site half. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.SignedGram

open Finset Sarkozy.SpectralD.StarMatrix
open scoped BigOperators Matrix

variable {U : Type*} [Fintype U] [DecidableEq U]

theorem nonsingleton_products {R : Type*} [CommRing R] (x : U → R) :
    ∑ S ∈ supports U, ∏ t ∈ S,x t = (∏ t, (1+x t))-1-∑ t,x t := by
  let singles := (univ : Finset U).image (fun i => ({i} : Finset U))
  have hpartition : (univ : Finset U).powerset = insert ∅ (singles ∪ supports U) := by
    ext S
    simp only [mem_powerset,subset_univ,mem_insert,mem_union,true_iff,mem_supports]
    by_cases hS : S=∅
    · exact Or.inl hS
    have hs := card_pos.mpr (nonempty_iff_ne_empty.mpr hS)
    by_cases hc : 2 ≤ S.card
    · exact Or.inr (Or.inr hc)
    obtain ⟨i,hi⟩ := card_eq_one.mp (show S.card=1 by omega)
    exact Or.inr (Or.inl (mem_image.mpr ⟨i,mem_univ _,hi.symm⟩))
  have hzero : (∅ : Finset U) ∉ singles ∪ supports U := by
    simp [singles,mem_supports]
  have hdis : Disjoint singles (supports U) := by
    apply disjoint_left.mpr
    intro S hS hT
    obtain ⟨i,_,rfl⟩ := mem_image.mp hS
    have hs := mem_supports.mp hT
    simp at hs
  have hone : ∑ S ∈ singles, ∏ t ∈ S,x t = ∑ t,x t := by
    rw [show singles=(univ : Finset U).image (fun i => ({i}:Finset U)) from rfl,sum_image (fun _ _ _ _ h => singleton_inj.mp h)]
    simp
  rw [prod_one_add,hpartition,sum_insert hzero,sum_union hdis,hone,prod_empty]
  ring

noncomputable def supportMatrix (d : U → U → ℤ) : Matrix U (supports U) ℂ :=
  fun i S => ((∏ t ∈ S.val,d t i : ℤ):ℂ)

def supportGram (d : U → U → ℤ) (i j : U) : ℤ :=
  (∏ t,(1+d t i*d t j))-1-∑ t,d t i*d t j

theorem matrix_gram (d : U → U → ℤ) : supportMatrix d*(supportMatrix d)ᴴ=castMatrix (supportGram d) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,supportMatrix,star_intCast,castMatrix,supportGram]
  norm_cast
  rw [sum_coe_sort (supports U) (fun S => (∏ t ∈ S,d t i)*∏ t ∈ S,d t j),←nonsingleton_products (fun t => d t i*d t j)]
  exact sum_congr rfl fun S _ => (prod_mul_distrib).symm

end Sarkozy.RecordInduction.UpperPrime.SignedGram
