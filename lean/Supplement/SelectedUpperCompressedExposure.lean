module

public import Sarkozy.SpectralD.SmallExtractionCounts

/-! Exposure of a size-two compressed witness with the complement cover.
Its two selected edges are absent from the free set. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.CompressedSize

open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings

private theorem free_degree {α β : Type*} [DecidableEq α] [DecidableEq β]
    (key : α → β) (E P A : Finset α) (w : Fin 2 → α)
    (hw : ∀ i, w i ∈ P) (hP : P ⊆ E) {d : ℕ}
    (hd : ∀ b, (E.filter (fun e => key e = b)).card ≤ d+1) :
    ((E \ (P ∪ A)).filter (fun e => key e ∈ univ.image (fun i => key (w i)))).card ≤ 2*d := by
  let F := E \ (P ∪ A)
  let kin (i : Fin 2) := F.filter (fun e => key e = key (w i))
  have hsub : F.filter (fun e => key e ∈ univ.image (fun i => key (w i))) ⊆ univ.biUnion kin := by
    intro e he
    obtain ⟨hf,hk⟩ := mem_filter.mp he
    obtain ⟨i,_,hi⟩ := mem_image.mp hk
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hf,hi.symm⟩⟩
  have hbound (i : Fin 2) : (kin i).card ≤ d := by
    let T := E.filter (fun e => key e = key (w i))
    have hwi : w i ∈ T := mem_filter.mpr ⟨hP (hw i),rfl⟩
    have hs : kin i ⊆ T.erase (w i) := by
      intro e he
      obtain ⟨hf,heq⟩ := mem_filter.mp he
      exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hf).2 (mem_union_left _ (h ▸ hw i)),
        mem_filter.mpr ⟨(mem_sdiff.mp hf).1,heq⟩⟩
    have h := card_le_card hs
    rw [card_erase_of_mem hwi] at h
    have ht := hd (key (w i))
    change T.card ≤ _ at ht
    omega
  apply ((card_le_card hsub).trans card_biUnion_le).trans
  calc _ ≤ ∑ _ : Fin 2, d := sum_le_sum fun i _ => hbound i
       _ = _ := by simp

variable {U : Type*} [Fintype U] [DecidableEq U]

theorem complement_cover (E P A : Finset (U × U)) (w : Fin 2 → U × U) :
    IsCover E P A w (univ \ witV w) (univ \ witW w) := by
  have hV : univ \ witV w = univ.filter (fun j => ∀ i, (w i).1 ≠ j) := by
    ext j
    simp only [witV,mem_sdiff,mem_univ,mem_image,true_and,not_exists,mem_filter]
  have hW : univ \ witW w = univ.filter (fun j => ∀ i, (w i).2 ≠ j) := by
    ext j
    simp only [witW,mem_sdiff,mem_univ,mem_image,true_and,not_exists,mem_filter]
  rw [hV,hW]
  exact isCover_compl E P A w

theorem exposure (G : OrientedGraph U) (E P A : Finset (U × U)) (w : Fin 2 → U × U)
    (hw : IsWitness E P A w) (hP : P ⊆ E) {d d₀ : ℕ}
    (hL : ∀ v, (E.filter (fun e => e.1 = v)).card ≤ d+1)
    (hR : ∀ v, (E.filter (fun e => e.2 = v)).card ≤ d+1)
    (h₀ : ∀ v, rowsDeg0 G v ≤ d₀) :
    cmpEx G (E \ (P ∪ A)) (witV w) (witW w) (univ \ witV w) (univ \ witW w) ≤ 4*(d+d₀) := by
  have bound (V : Finset U) : edgesIn G V + edgesBetween G V (univ \ V) ≤ V.card*d₀ := by
    let C := univ \ V
    have hVC (i) (hi : i ∈ V) (hC : i ∈ C) := (mem_sdiff.mp hC).2 hi
    obtain ⟨ord,hI,hC,_,h2,_⟩ := cmp_exists_order G V C hVC (fun _ => 0)
    rw [←cmp_sum_ordT G V C ord hI hVC (fun i hi v hv => hC i hi v (hVC v hv)) h2]
    calc _ ≤ ∑ _i ∈ V, d₀ := sum_le_sum fun i _ => (ordT_le_deg G ord i).trans (h₀ i)
         _ = _ := by simp
  have hv := bound (witV w)
  have hz := bound (witW w)
  rw [witV,card_image_of_injective _ hw.injective_fst,card_univ,Fintype.card_fin] at hv
  rw [witW,card_image_of_injective _ hw.injective_snd,card_univ,Fintype.card_fin] at hz
  have hx := free_degree Prod.fst E P A w hw.mem hP hL
  have hy := free_degree Prod.snd E P A w hw.mem hP hR
  change ((E \ (P ∪ A)).filter (fun e => e.1 ∈ witV w)).card ≤ _ at hx
  change ((E \ (P ∪ A)).filter (fun e => e.2 ∈ witW w)).card ≤ _ at hy
  change edgesIn G (witV w) + edgesBetween G (witV w) (univ \ witV w) ≤ 2*d₀ at hv
  change edgesIn G (witW w) + edgesBetween G (witW w) (univ \ witW w) ≤ 2*d₀ at hz
  unfold cmpEx
  omega

end Sarkozy.RecordInduction.UpperPrime.CompressedSize
