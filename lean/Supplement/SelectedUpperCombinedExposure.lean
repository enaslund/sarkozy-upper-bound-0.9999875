module

public import Supplement.SelectedUpperCompressedExposure

/-! Count free incident pairs and internal half-edges together at each
witness site. This uses its total degree even when the largest half and
cross degrees occur at different sites. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.CompressedSize

open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings

private theorem side {α β : Type*} [DecidableEq α] [DecidableEq β]
    (key : α → β) (deg : β → ℕ) (E P A : Finset α) (w : Fin 2 → α)
    (hw : ∀ i, w i ∈ P) (hP : P ⊆ E) (hinj : Function.Injective (fun i => key (w i)))
    {d : ℕ} (hd : ∀ v, (E.filter (fun e => key e = v)).card + deg v ≤ d+1) :
    ((E \ (P ∪ A)).filter (fun e => key e ∈ univ.image (fun i => key (w i)))).card +
      ∑ v ∈ univ.image (fun i => key (w i)), deg v ≤ 2*d := by
  let F := E \ (P ∪ A)
  let kin (i : Fin 2) := F.filter (fun e => key e = key (w i))
  have hsub : F.filter (fun e => key e ∈ univ.image (fun i => key (w i))) ⊆ univ.biUnion kin := by
    intro e he
    obtain ⟨hf,hk⟩ := mem_filter.mp he
    obtain ⟨i,_,hi⟩ := mem_image.mp hk
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hf,hi.symm⟩⟩
  have hbound (i : Fin 2) : (kin i).card + deg (key (w i)) ≤ d := by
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
    change T.card + _ ≤ _ at ht
    have hpos := card_pos.mpr (show T.Nonempty from ⟨_,hwi⟩)
    omega
  rw [sum_image (fun _ _ _ _ h => hinj h)]
  apply (Nat.add_le_add_right ((card_le_card hsub).trans card_biUnion_le) _).trans
  rw [←sum_add_distrib]
  calc _ ≤ ∑ _ : Fin 2, d := sum_le_sum fun i _ => hbound i
       _ = _ := by simp

variable {U : Type*} [Fintype U] [DecidableEq U]

theorem exposure_of_total (G : OrientedGraph U) (E P A : Finset (U × U)) (w : Fin 2 → U × U)
    (hw : IsWitness E P A w) (hP : P ⊆ E) {d : ℕ}
    (hL : ∀ v, (E.filter (fun e => e.1 = v)).card + rowsDeg0 G v ≤ d+1)
    (hR : ∀ v, (E.filter (fun e => e.2 = v)).card + rowsDeg0 G v ≤ d+1) :
    cmpEx G (E \ (P ∪ A)) (witV w) (witW w) (univ \ witV w) (univ \ witW w) ≤ 4*d := by
  have bound (V : Finset U) : edgesIn G V + edgesBetween G V (univ \ V) ≤ ∑ v ∈ V, rowsDeg0 G v := by
    let C := univ \ V
    have hVC (i) (hi : i ∈ V) (hC : i ∈ C) := (mem_sdiff.mp hC).2 hi
    obtain ⟨ord,hI,hC,_,h2,_⟩ := cmp_exists_order G V C hVC (fun _ => 0)
    rw [←cmp_sum_ordT G V C ord hI hVC (fun i hi v hv => hC i hi v (hVC v hv)) h2]
    exact sum_le_sum fun v _ => ordT_le_deg G ord v
  have hx := side Prod.fst (rowsDeg0 G) E P A w hw.mem hP hw.injective_fst hL
  have hy := side Prod.snd (rowsDeg0 G) E P A w hw.mem hP hw.injective_snd hR
  change ((E \ (P ∪ A)).filter (fun e => e.1 ∈ witV w)).card + ∑ v ∈ witV w, rowsDeg0 G v ≤ _ at hx
  change ((E \ (P ∪ A)).filter (fun e => e.2 ∈ witW w)).card + ∑ v ∈ witW w, rowsDeg0 G v ≤ _ at hy
  have hv := bound (witV w)
  have hz := bound (witW w)
  unfold cmpEx
  omega

end Sarkozy.RecordInduction.UpperPrime.CompressedSize
