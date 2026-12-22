module

public import Supplement.SelectedUpperOrderedClasses

/-! A restricted class count. Selecting classes whose present edges all belong to a subgraph
only charges the available witness pairs and arms of that subgraph. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.CompressedSize

open Finset Sarkozy.Extraction

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]


theorem card_restricted (rank : Edge X Y → ℕ) (E G : Finset (Edge X Y)) (hinj : Set.InjOn rank E) :
    ((compressedPartition rank E).filter fun d => d.1 ⊆ G).card ≤ orderedCount rank G := by
  classical
  let arm (e : Edge X Y) := ((after rank e (rowArms G e)) ×ˢ (after rank e (colArms G e))).image
    (fun uv => datumB rank E e uv.1 uv.2)
  let conn (e : Edge X Y) := (partners rank G e).biUnion
    (fun f => (after rank e (con G e f)).powerset.image (fun T => datumA rank E T e f))
  have hCover : ((compressedPartition rank E).filter fun d => d.1 ⊆ G) ⊆ G.biUnion (fun e => conn e ∪ arm e) := by
    intro d hd
    obtain ⟨hd,hG⟩ := mem_filter.mp hd
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hd
    obtain ⟨hSE,hns⟩ := mem_nonstars.mp hS
    obtain ⟨e,he,hcases⟩ := compressedDatum_spec rank E hns
    rcases hcases with ha | hb
    · obtain ⟨f,hf,hd⟩ := ha
      obtain ⟨hfS,hdf⟩ := mem_filter.mp hf.1
      rw [hd] at hG
      have heG : e ∈ G := hG (by simp [datumA])
      have hfG : f ∈ G := hG (by simp [datumA])
      refine mem_biUnion.mpr ⟨e,heG,?_⟩
      have hlt : rank e < rank f := lt_of_le_of_ne (he.2 f hfS) fun h =>
        hdf.1 (congrArg Prod.fst (hinj (hSE he.1) (hSE hfS) h))
      apply mem_union.mpr
      left
      refine mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨hfG,hlt,hdf⟩,?_⟩
      refine mem_image.mpr ⟨S ∩ con E e f,mem_powerset.mpr (fun g hg => mem_filter.mpr ⟨mem_filter.mpr ⟨hG (mem_union_right _ hg), (mem_filter.mp (mem_inter.mp hg).2).2⟩,he.2 g (mem_inter.mp hg).1⟩),?_⟩
      rw [hd]
      unfold datumA
      have hdif : con E e f \ (S ∩ con E e f) = con E e f \ S := by ext x; simp
      rw [inter_assoc,inter_self,hdif]
    · obtain ⟨_,u,v,hu,hv,hd⟩ := hb
      rw [hd] at hG
      have heG : e ∈ G := hG (by simp [datumB])
      have huG : u ∈ G := hG (by simp [datumB])
      have hvG : v ∈ G := hG (by simp [datumB])
      refine mem_biUnion.mpr ⟨e,heG,?_⟩
      have hum := mem_filter.mp hu.1
      have hvm := mem_filter.mp hv.1
      apply mem_union.mpr
      right
      exact mem_image.mpr ⟨(u,v),mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨huG,hum.2⟩,he.2 u hum.1⟩,
          mem_filter.mpr ⟨mem_filter.mpr ⟨hvG,hvm.2⟩,he.2 v hvm.1⟩⟩,hd.symm⟩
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
