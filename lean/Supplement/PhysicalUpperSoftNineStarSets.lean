module

public import Supplement.PhysicalUpperSoftNineTree
public import Supplement.PhysicalUpperSoftNineExpansion

/-! Identification of the star family in the spectral expansion with the
row and column stars of the disjoint-pair extraction. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Grouped
open Finset Sarkozy.Extraction Sarkozy.SpectralD.StarMatrix

private theorem mem_spectral_stars {U : Type*} [Fintype U] [DecidableEq U] (E : Finset (U × U)) :
    E∈starSets U ↔ IsStar E := by
  simp only [starSets,mem_union]
  constructor
  · rintro ((h|h)|h)
    · obtain ⟨e,_,rfl⟩ := mem_image.mp h
      exact isStar_of_card_eq_one (card_singleton _)
    · obtain ⟨⟨i,S⟩,hs,rfl⟩ := mem_image.mp h
      have h2 := mem_supports.mp (mem_product.mp hs).2
      apply Or.inl (isRowStar_iff.mpr ⟨card_pos.mp (by rw [card_leftStar]; omega),i,?_⟩)
      intro e he
      obtain ⟨j,_,rfl⟩ := mem_image.mp he
      rfl
    · obtain ⟨⟨S,j⟩,hs,rfl⟩ := mem_image.mp h
      have h2 := mem_supports.mp (mem_product.mp hs).1
      apply Or.inr (isColStar_iff.mpr ⟨card_pos.mp (by rw [card_rightStar]; omega),j,?_⟩)
      intro e he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      rfl
  · intro h
    by_cases one : E.card=1
    · obtain ⟨e,rfl⟩ := card_eq_one.mp one
      exact Or.inl (Or.inl (mem_image.mpr ⟨e,mem_univ _,rfl⟩))
    rcases h with hr|hc
    · obtain ⟨ne,i,hi⟩ := isRowStar_iff.mp hr
      let S := E.image Prod.snd
      have eS : leftStar i S=E := by
        ext e
        constructor
        · rintro he
          obtain ⟨j,hj,rfl⟩ := mem_image.mp he
          obtain ⟨u,hu,eq⟩ := mem_image.mp hj
          rw [←eq,←hi u hu]
          exact hu
        · intro he
          exact mem_image.mpr ⟨e.2,mem_image.mpr ⟨e,he,rfl⟩,Prod.ext (hi e he).symm rfl⟩
      have c : S.card=E.card := (card_leftStar i S).symm.trans (congrArg Finset.card eS)
      have pos := card_pos.mpr ne
      exact Or.inl (Or.inr (mem_image.mpr ⟨(i,S),mem_product.mpr ⟨mem_univ _,mem_supports.mpr (show 2≤S.card by omega)⟩,eS⟩))
    · obtain ⟨ne,j,hj⟩ := isColStar_iff.mp hc
      let S := E.image Prod.fst
      have eS : rightStar S j=E := by
        ext e
        constructor
        · rintro he
          obtain ⟨i,hi,rfl⟩ := mem_image.mp he
          obtain ⟨u,hu,eq⟩ := mem_image.mp hi
          rw [←eq,←hj u hu]
          exact hu
        · intro he
          exact mem_image.mpr ⟨e.1,mem_image.mpr ⟨e,he,rfl⟩,Prod.ext rfl (hj e he).symm⟩
      have c : S.card=E.card := (card_rightStar S j).symm.trans (congrArg Finset.card eS)
      have pos := card_pos.mpr ne
      exact Or.inr (mem_image.mpr ⟨(S,j),mem_product.mpr ⟨mem_supports.mpr (show 2≤S.card by omega),mem_univ _⟩,eS⟩)

theorem nonstarSets_eq (D : Coeff) : nonstarSets D=nonstars (occupied D) := by
  ext E
  simp only [nonstarSets,nonstars,mem_sdiff,mem_insert,mem_spectral_stars,mem_filter,isNonstar_iff_not]

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Grouped
