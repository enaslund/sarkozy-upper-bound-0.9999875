module

public import Sarkozy.Extraction.CompressedPartition
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The number of canonical compressed classes can be bounded directly from
the cross graph. For a first disjoint partner only the two connectors need
to be recorded. Otherwise the two first arms determine the whole class. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.CompressedSize

open Finset Sarkozy.Extraction

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]
abbrev Edge (X Y : Type*) := X × Y

def partners (rank : Edge X Y → ℕ) (E : Finset (Edge X Y)) (e : Edge X Y) :=
  E.filter fun f => rank e < rank f ∧ e.1 ≠ f.1 ∧ e.2 ≠ f.2

def count (rank : Edge X Y → ℕ) (E : Finset (Edge X Y)) :=
  ∑ e ∈ E, ((∑ f ∈ partners rank E e, 2^(con E e f).card) +
    (rowArms E e).card*(colArms E e).card)

theorem card_le (rank : Edge X Y → ℕ) (E : Finset (Edge X Y)) (hinj : Set.InjOn rank E) :
    (compressedPartition rank E).card ≤ count rank E := by
  classical
  let arm (e : Edge X Y) := ((rowArms E e) ×ˢ (colArms E e)).image
    (fun uv => datumB rank E e uv.1 uv.2)
  let conn (e : Edge X Y) := (partners rank E e).biUnion
    (fun f => (con E e f).powerset.image (fun T => datumA rank E T e f))
  have hCover : compressedPartition rank E ⊆ E.biUnion (fun e => conn e ∪ arm e) := by
    intro d hd
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hd
    obtain ⟨hSE,hns⟩ := mem_nonstars.mp hS
    obtain ⟨e,he,hcases⟩ := compressedDatum_spec rank E hns
    refine mem_biUnion.mpr ⟨e,hSE he.1,?_⟩
    rcases hcases with ha | hb
    · obtain ⟨f,hf,hd⟩ := ha
      obtain ⟨hfS,hdf⟩ := mem_filter.mp hf.1
      have hlt : rank e < rank f := lt_of_le_of_ne (he.2 f hfS) fun h =>
        hdf.1 (congrArg Prod.fst (hinj (hSE he.1) (hSE hfS) h))
      apply mem_union.mpr
      left
      refine mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨hSE hfS,hlt,hdf⟩,?_⟩
      refine mem_image.mpr ⟨S ∩ con E e f,mem_powerset.mpr inter_subset_right,?_⟩
      rw [hd]
      unfold datumA
      have hdif : con E e f \ (S ∩ con E e f) = con E e f \ S := by ext x; simp
      rw [inter_assoc,inter_self,hdif]
    · obtain ⟨_,u,v,hu,hv,hd⟩ := hb
      have hum := mem_filter.mp hu.1
      have hvm := mem_filter.mp hv.1
      apply mem_union.mpr
      right
      exact mem_image.mpr ⟨(u,v),mem_product.mpr
        ⟨mem_filter.mpr ⟨hSE hum.1,hum.2⟩,mem_filter.mpr ⟨hSE hvm.1,hvm.2⟩⟩,hd.symm⟩
  apply ((card_le_card hCover).trans card_biUnion_le).trans
  apply sum_le_sum
  intro e _
  refine (card_union_le _ _).trans (add_le_add ?_ ?_)
  · refine card_biUnion_le.trans ?_
    apply sum_le_sum
    intro f _
    exact card_image_le.trans_eq (card_powerset _)
  · exact card_image_le.trans_eq (card_product _ _)

end Sarkozy.RecordInduction.UpperPrime.CompressedSize
