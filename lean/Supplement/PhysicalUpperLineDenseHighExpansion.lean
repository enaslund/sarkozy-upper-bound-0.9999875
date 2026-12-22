module

public import Supplement.PhysicalUpperLineDenseHighNonstar
public import Sarkozy.UpperReference.UpperStars

/-! The collision-free dense character product splits into its constant,
complete stars and actual-support nonstars, with the entire collision kernel
subtracted. The collision price uses translation-uniform coordinates. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.WeakExtraction
open Finset Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVRecords Sarkozy.Recentering
variable {p : ℕ} [Fact p.Prime] {s : Bool}

noncomputable def collisionPart (D : Insertion.Coeff) (x y : I → ZMod p) : ℝ :=
  if ∀ i j,x i≠y j then 0 else softKer (fun i j => (D i j:ℝ)) x y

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

private theorem empty_not_star (U : Type*) [Fintype U] [DecidableEq U] : (∅ : Finset (U × U)) ∉ starSets U := by
  intro h
  simp only [starSets,mem_union] at h
  rcases h with h|h
  · rcases h with h|h
    · obtain ⟨_,_,he⟩ := mem_image.mp h
      simp at he
    · obtain ⟨⟨i,S⟩,hs,he⟩ := mem_image.mp h
      have h2 : 2≤S.card := mem_supports.mp (mem_product.mp hs).2
      have hc : (leftStar i S).card=0 := congrArg Finset.card he
      rw [card_leftStar] at hc
      omega
  · obtain ⟨⟨S,j⟩,hs,he⟩ := mem_image.mp h
    have h2 : 2≤S.card := mem_supports.mp (mem_product.mp hs).1
    have hc : (rightStar S j).card=0 := congrArg Finset.card he
    rw [card_rightStar] at hc
    omega

private theorem off_support (D : Insertion.Coeff) {E : Finset (I × I)} (ho : ¬ E ⊆ occupied D) (x y : I → ZMod p) :
    expTerm (fun i j => (D i j:ℝ)) E x y=0 := by
  obtain ⟨e,he,hz⟩ := not_subset.mp ho
  have zero : D e.1 e.2=0 := by simpa [occupied] using hz
  exact prod_eq_zero he (by simp [zero])

private theorem split_sum {α : Type*} [Fintype α] [DecidableEq α] (S : Finset (Finset α))
    (M : Finset α) (f : Finset α → ℝ) (he : ∅∉S) (hf : f ∅=1)
    (hz : ∀ E, ¬E ⊆ M → f E=0) :
    (∑ E ∈ (univ : Finset α).powerset,f E)=1+(∑ E ∈ S,f E)+(∑ E ∈ M.powerset \ insert ∅ S,f E) := by
  classical
  let A := (univ : Finset α).powerset
  let T := insert ∅ S
  have sub : T⊆A := fun E _ => mem_powerset.mpr (subset_univ E)
  have small : M.powerset \ T ⊆ A \ T := sdiff_subset_sdiff (powerset_mono.mpr (subset_univ _)) (by rfl)
  have eq : (∑ E ∈ A \ T,f E)=∑ E ∈ M.powerset \ T,f E := by
    apply (sum_subset small ?_).symm
    intro E hE hn
    exact hz E (fun h => hn (mem_sdiff.mpr ⟨mem_powerset.mpr h,(mem_sdiff.mp hE).2⟩))
  change (∑ E ∈ A,f E)=_
  rw [←sum_sdiff sub (f:=f),eq,show T=insert ∅ S from rfl,sum_insert he,hf]
  ring

theorem full_expansion (D : Insertion.Coeff) (x y : I → ZMod p) :
    softKer (fun i j => (D i j:ℝ)) x y =
      1+softStarPart (fun i j => (D i j:ℝ)) x y+nonstar D x y := by
  rw [softKer_expand,softStarPart_eq_sum_starSets]
  have sets : (occupied D).powerset \ insert ∅ (starSets I)=nonstars (occupied D) := by
    ext E
    simp only [nonstars,mem_sdiff,mem_insert,mem_spectral_stars,mem_filter,isNonstar_iff_not]
  unfold nonstar
  rw [←sets]
  exact split_sum (starSets I) (occupied D) (fun E => expTerm (fun i j => (D i j:ℝ)) E x y)
    (empty_not_star I) (by simp [expTerm]) (fun _ h => off_support D h x y)

theorem raw_expansion (D : Insertion.Coeff) (x y : I → ZMod p) :
    Hdense (fun i j => (D i j:ℝ)) x y =
      1+softStarPart (fun i j => (D i j:ℝ)) x y+nonstar D x y-collisionPart D x y := by
  rw [←full_expansion]
  unfold Hdense collisionPart softKer
  rw [Fintype.prod_prod_type]
  by_cases h : ∀ i j,x i≠y j
  · rw [ite_eq_left h,ite_eq_left h,one_mul,sub_zero]
    rfl
  · rw [ite_eq_right h,ite_eq_right h,zero_mul,sub_self]

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.WeakExtraction
