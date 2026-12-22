module

public import Supplement.SelectedUpperChamberRows

/-! The cylinder checks imply a disjoint cover of the physical nonstars. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.Chamber.Certificate

open Finset Sarkozy.Extraction Sarkozy.ExtractionK

set_option synthInstance.maxSize 8192
set_option maxRecDepth 20000

variable (c : Kind)

theorem witness (i : (Row c)) : IsWitness (allEdges c) ((P c) i) ((A c) i) ((W c) i) := by
  obtain ⟨hm,hx,hy,hd⟩ := (witness_checks c) i
  exact ⟨hm,hx,hy,hd⟩

theorem cover (i : (Row c)) : IsCover (allEdges c) ((P c) i) ((A c) i) ((W c) i) ((X c) i) ((Y c) i) := by
  obtain ⟨hx,hy,hc⟩ := (cover_checks c) i
  exact ⟨hx,hy,hc⟩

theorem cycle_count (i : (Row c)) : twoCycleCount (witnessIdx ((P c) i) ((W c) i)) = (table c)[i].cycles := by
  obtain ⟨b, hb, hcount⟩ := (rectangle_checks c) i
  rw [hb]
  have ht : ∀ b : Fin 4, F3Kernel.Components.ReachTransitive 2 (2*b.val) := by
    unfold F3Kernel.Components.ReachTransitive
    decide +kernel
  rw [← F3Kernel.Components.count_eq (ht b)]
  exact hcount

private theorem edge_mem (m : ℕ) (k : Fin 24) (hk : m.testBit k) : edgeAt c k ∈ edges c m :=
  mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩

theorem disjoint_classes : (↑(univ : Finset (Row c)) : Set (Row c)).PairwiseDisjoint (family c) := by
  intro i _ j _ hij
  obtain ⟨k,hk|hk⟩ := (conflicts c) i j hij
  · apply disjoint_left.mpr
    intro S hSi hSj
    exact (mem_sdiff.mp ((mem_cls.mp hSj).2 ((mem_cls.mp hSi).1 ((edge_mem c) _ k hk.1)))).2 ((edge_mem c) _ k hk.2)
  · apply disjoint_left.mpr
    intro S hSi hSj
    exact (mem_sdiff.mp ((mem_cls.mp hSi).2 ((mem_cls.mp hSj).1 ((edge_mem c) _ k hk.1)))).2 ((edge_mem c) _ k hk.2)

private theorem remaining_card {X Z : Type*} [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
    (T : Finset (X × Z)) {m : ℕ} (hc : T.card = 24) (hs : 1 + T.card +
      ∑ j : X, (2^rowDeg T j-1-rowDeg T j) + ∑ k : Z, (2^colDeg T k-1-colDeg T k) = m) :
    (nonstars T).card ≤ 2^24 - m := by
  have h := card_nonstars_add T
  rw [hs,hc] at h
  omega

theorem exhaustive : univ.biUnion (family c) = nonstars (allEdges c) := by
  apply eq_of_subset_of_card_le
  · intro S hS
    obtain ⟨i,_,hSi⟩ := mem_biUnion.mp hS
    obtain ⟨hP,hA⟩ := mem_cls.mp hSi
    have hw := witness c i
    apply mem_nonstars.mpr
    refine ⟨hA.trans sdiff_subset,isNonstar_iff.mpr ⟨(W c) i 0,hP (hw.mem 0),(W c) i 1,hP (hw.mem 1),?_,?_⟩⟩
    · exact fun h => (by decide : (0 : Fin 2) ≠ 1) (hw.injective_fst h)
    · exact fun h => (by decide : (0 : Fin 2) ≠ 1) (hw.injective_snd h)
  · rw [card_biUnion (disjoint_classes c)]
    have hf (i : (Row c)) : ((family c) i).card = 2^((free c) i).card := card_cls ((data_checks c) i).1 ((data_checks c) i).2.2
    simp only [hf,(mass c)]
    exact remaining_card (allEdges c) ((congrArg Finset.card (cross_eq c)).symm.trans (cross_count c)) (stars_count c)

end Sarkozy.RecordInduction.UpperPrime.Chamber.Certificate
