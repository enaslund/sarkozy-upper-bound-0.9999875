module

public import Supplement.SelectedMiddleL20CylinderRecords
public import Sarkozy.Extraction.CompressedPartition

/-! Disjointness and mass certify that the 148 two-witness cylinders cover
every one of the 65,467 nonstar subgraphs. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Cylinder
open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.L20Cap

set_option maxHeartbeats 4800000
set_option maxRecDepth 32000

private theorem mask_lt : ∀ i : Row, (data i).yes < 2^16 := by decide +kernel

private theorem conflicts : ∀ i j : Row, i≠j →
    (data i).yes &&& (data j).no ≠0 ∨ (data j).yes &&& (data i).no ≠0 := by decide +kernel

private theorem shared {i j : Row} (h : (data i).yes &&& (data j).no ≠0) :
    ∃ e, e ∈ P (data i) ∧ e ∈ A (data j) := by
  let n := (data i).yes &&& (data j).no
  have hk : n.log2 < 16 := (Nat.log2_lt h).mpr (Nat.and_le_left.trans_lt (mask_lt i))
  let k : I := ⟨n.log2,hk⟩
  have he : (data i).yes.testBit k ∧ (data j).no.testBit k := by
    simpa only [Nat.testBit_and,Bool.and_eq_true] using Nat.testBit_log2 h
  exact ⟨edges k,mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,he.1⟩,rfl⟩,
    mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,he.2⟩,rfl⟩⟩

theorem disjoint_classes : (↑(univ : Finset Row) : Set Row).PairwiseDisjoint family := by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro S hi hj
  rcases conflicts i j hij with h|h
  · obtain ⟨e,hp,ha⟩ := shared h
    exact (mem_sdiff.mp ((mem_cls.mp hj).2 ((mem_cls.mp hi).1 hp))).2 ha
  · obtain ⟨e,hp,ha⟩ := shared h
    exact (mem_sdiff.mp ((mem_cls.mp hi).2 ((mem_cls.mp hj).1 hp))).2 ha

private theorem nonstar_count {U : Type*} [Fintype U] [DecidableEq U] (T : Finset (U×U))
    (h : 1+T.card + ∑ j : U,(2^rowDeg T j-1-rowDeg T j) + ∑ j : U,(2^colDeg T j-1-colDeg T j)=69)
    (hc : T.card=16) : (nonstars T).card≤65467 := by
  have H := card_nonstars_add T
  rw [h,hc] at H; omega

theorem exhaustive : univ.biUnion family=nonstars Ex16 := by
  apply eq_of_subset_of_card_le
  · apply biUnion_subset.mpr
    intro i _ S hi
    obtain ⟨hp,ha⟩ := mem_cls.mp hi
    have h := witness i
    apply mem_nonstars.mpr
    refine ⟨ha.trans sdiff_subset,isNonstar_iff.mpr ⟨(W (data i)) 0,hp (h.mem 0),(W (data i)) 1,hp (h.mem 1),?_,?_⟩⟩
    · exact fun he => (by decide : (0:Fin 2)≠1) (h.injective_fst he)
    · exact fun he => (by decide : (0:Fin 2)≠1) (h.injective_snd he)
  · have h : ∀ i, (family i).card=mass i := fun i => card_cls (valid i).1 (valid i).2.2
    rw [card_biUnion disjoint_classes]
    simp only [h,total_mass]
    have hs : 1+Ex16.card + ∑ j : V, (2^rowDeg Ex16 j-1-rowDeg Ex16 j) +
        ∑ j : V, (2^colDeg Ex16 j-1-colDeg Ex16 j) = 69 := by decide +kernel
    exact nonstar_count Ex16 hs card_Ex16

end Sarkozy.RecordInduction.MiddleRoot.L20.Cylinder
