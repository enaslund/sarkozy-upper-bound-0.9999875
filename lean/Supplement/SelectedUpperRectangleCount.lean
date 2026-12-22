module

public import Supplement.SelectedUpperOrderedClasses
public import Sarkozy.F3Kernel.Components
public import Sarkozy.ExtractionK.Compressed

/-! The factor of two in a two-edge witness occurs only for a complete
rectangle. Counting those exceptional classes separately improves the
extraction constant for the eighteen-site cuts. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.CompressedSize

open Finset Sarkozy.Extraction Sarkozy.ExtractionK

theorem beta_of_diagonal (K : Finset (Fin 2 × Fin 2)) (hK : ∀ i, (i,i) ∈ K) :
    twoCycleCount K = if K=univ then 1 else 0 := by
  have all : ∀ T : Finset (Fin 2 × Fin 2), (∀ i, (i,i) ∈ T) →
      ∃ b : Fin 4, T = F3Kernel.Components.rectangle 2 (2*b.val) ∧
        F3Kernel.Components.count 2 (2*b.val) = (if T=univ then 1 else 0) := by decide +kernel
  obtain ⟨b,hb,hc⟩ := all K hK
  have ht : ∀ j : Fin 4, F3Kernel.Components.ReachTransitive 2 (2*j.val) := by
    unfold F3Kernel.Components.ReachTransitive
    decide +kernel
  rw [←hc,hb,←F3Kernel.Components.count_eq (ht b)]

theorem factor_bound {U : Type*} [DecidableEq U] {E P A : Finset (U × U)}
    {w : Fin 2 → U × U} (hw : IsWitness E P A w) :
    (2:ℝ)^twoCycleCount (witnessIdx P w) ≤ if 4 ≤ P.card then 2 else 1 := by
  rw [beta_of_diagonal _ (witnessIdx_diag hw.mem)]
  split_ifs with hfull hbig hbig
  · norm_num
  · exfalso
    apply hbig
    let code (e : Fin 2 × Fin 2) := ((w e.1).1,(w e.2).2)
    have hI : Function.Injective code := by
      intro i j hij
      have hfst := congrArg (fun t : U × U => t.1) hij
      have hsnd := congrArg (fun t : U × U => t.2) hij
      change (w i.1).1 = (w j.1).1 at hfst
      change (w i.2).2 = (w j.2).2 at hsnd
      exact Prod.ext (hw.injective_fst hfst) (hw.injective_snd hsnd)
    have hs : univ.image code ⊆ P := by
      intro e he
      obtain ⟨a,_,rfl⟩ := mem_image.mp he
      exact mem_witnessIdx.mp (hfull ▸ mem_univ a)
    have hC := card_le_card hs
    simpa only [card_image_of_injective _ hI,card_univ,Fintype.card_prod,Fintype.card_fin] using hC
  · norm_num
  · norm_num

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]
def rectangleCount (rank : Edge X Y → ℕ) (E : Finset (Edge X Y)) :=
  ∑ e ∈ E, ((partners rank E e).filter (fun f => (con E e f).card=2)).card

theorem big_class_le (rank : Edge X Y → ℕ) (E : Finset (Edge X Y)) (hinj : Set.InjOn rank E) :
    ((compressedPartition rank E).filter (fun d => 4 ≤ d.1.card)).card ≤ rectangleCount rank E := by
  classical
  let keys := fun e => (partners rank E e).filter (fun f => (con E e f).card=2)
  let rows := fun e => (keys e).image (fun f => datumA rank E (con E e f) e f)
  have hCover : (compressedPartition rank E).filter (fun d => 4 ≤ d.1.card) ⊆ E.biUnion rows := by
    intro d hd
    obtain ⟨hclass,hbig⟩ := mem_filter.mp hd
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hclass
    obtain ⟨hSE,hns⟩ := mem_nonstars.mp hS
    obtain ⟨e,he,hcases⟩ := compressedDatum_spec rank E hns
    apply mem_biUnion.mpr
    refine ⟨e,hSE he.1,?_⟩
    rcases hcases with ha | hb
    · obtain ⟨f,hf,hd⟩ := ha
      obtain ⟨hfS,hdf⟩ := mem_filter.mp hf.1
      have hlt : rank e < rank f := lt_of_le_of_ne (he.2 f hfS) fun h =>
        hdf.1 (congrArg Prod.fst (hinj (hSE he.1) (hSE hfS) h))
      have hu : (con E e f).card ≤ 2 := by
        calc _ ≤ ({(e.1,f.2),(f.1,e.2)} : Finset (Edge X Y)).card :=
                card_le_card fun g hg => by simpa using (mem_filter.mp hg).2
             _ ≤ 2 := card_le_two
      rw [hd] at hbig
      change 4 ≤ (({e,f}:Finset (Edge X Y)) ∪ (S ∩ con E e f)).card at hbig
      have hc := card_union_le ({e,f}:Finset (Edge X Y)) (S ∩ con E e f)
      have h2 : ({e,f}:Finset (Edge X Y)).card ≤ 2 := card_le_two
      have hi := card_le_card (inter_subset_right (s₁:=S) (s₂:=con E e f))
      have hC : S ∩ con E e f = con E e f := eq_of_subset_of_card_le inter_subset_right (by omega)
      have hs : con E e f ⊆ S := hC ▸ inter_subset_left
      refine mem_image.mpr ⟨f,mem_filter.mpr ⟨mem_filter.mpr ⟨hSE hfS,hlt,hdf⟩,by omega⟩,?_⟩
      rw [hd]
      simp [datumA,hC,sdiff_eq_empty_iff_subset.mpr hs]
    · obtain ⟨_,u,v,_,_,hd⟩ := hb
      rw [hd] at hbig
      change 4 ≤ ({e,u,v}:Finset (Edge X Y)).card at hbig
      have h3 : ({e,u,v}:Finset (Edge X Y)).card ≤ 3 :=
        (card_insert_le ..).trans (Nat.add_le_add_right (card_le_two : ({u,v}:Finset (Edge X Y)).card ≤ 2) 1)
      omega
  exact ((card_le_card hCover).trans card_biUnion_le).trans (sum_le_sum (fun _ _ => card_image_le))

end Sarkozy.RecordInduction.UpperPrime.CompressedSize
