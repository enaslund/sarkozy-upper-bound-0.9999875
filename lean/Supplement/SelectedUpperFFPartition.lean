module

public import Supplement.SelectedUpperFFRows

/-! The cylinder checks imply a disjoint cover of the physical nonstars. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.FF.Certificate

open Finset Sarkozy.Extraction Sarkozy.ExtractionK

set_option maxRecDepth 20000

theorem witness (i : Row) : IsWitness allEdges (P i) (A i) (W i) := by
  obtain ⟨hm,hx,hy,hd⟩ := witness_checks i
  exact ⟨hm,hx,hy,hd⟩

theorem cover (i : Row) : IsCover allEdges (P i) (A i) (W i) (X i) (Y i) := by
  obtain ⟨hx,hy,hc⟩ := cover_checks i
  exact ⟨hx,hy,hc⟩

theorem no_cycle (i : Row) : twoCycleCount (witnessIdx (P i) (W i)) = 0 := by
  obtain ⟨b, hb⟩ := rectangle_checks i
  rw [hb]
  have ht : ∀ b : Fin 3, F3Kernel.Components.ReachTransitive 2 (2*b.val) := by
    unfold F3Kernel.Components.ReachTransitive
    decide +kernel
  rw [← F3Kernel.Components.count_eq (ht b)]
  exact (show ∀ j : Fin 3, F3Kernel.Components.count 2 (2*j.val) = 0 by decide +kernel) b

private theorem edge_mem (m : ℕ) (k : Fin 18) (hk : m.testBit k) : edge k ∈ edges m :=
  mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩

theorem disjoint_classes : (↑(univ : Finset Row) : Set Row).PairwiseDisjoint family := by
  intro i _ j _ hij
  obtain ⟨k,hk|hk⟩ := conflicts i j hij
  · apply disjoint_left.mpr
    intro S hSi hSj
    exact (mem_sdiff.mp ((mem_cls.mp hSj).2 ((mem_cls.mp hSi).1 (edge_mem _ k hk.1)))).2 (edge_mem _ k hk.2)
  · apply disjoint_left.mpr
    intro S hSi hSj
    exact (mem_sdiff.mp ((mem_cls.mp hSi).2 ((mem_cls.mp hSj).1 (edge_mem _ k hk.1)))).2 (edge_mem _ k hk.2)

private theorem remaining_card {X Z : Type*} [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
    (T : Finset (X × Z)) (hc : T.card = 18) (hs : 1 + T.card +
      ∑ j : X, (2^rowDeg T j-1-rowDeg T j) + ∑ k : Z, (2^colDeg T k-1-colDeg T k) = 47) :
    (nonstars T).card ≤ 262097 := by
  have h := card_nonstars_add T
  rw [hs,hc] at h
  omega

theorem exhaustive : univ.biUnion family = nonstars allEdges := by
  apply eq_of_subset_of_card_le
  · intro S hS
    obtain ⟨i,_,hSi⟩ := mem_biUnion.mp hS
    obtain ⟨hP,hA⟩ := mem_cls.mp hSi
    have hw := witness i
    apply mem_nonstars.mpr
    refine ⟨hA.trans sdiff_subset,isNonstar_iff.mpr ⟨W i 0,hP (hw.mem 0),W i 1,hP (hw.mem 1),?_,?_⟩⟩
    · exact fun h => (by decide : (0 : Fin 2) ≠ 1) (hw.injective_fst h)
    · exact fun h => (by decide : (0 : Fin 2) ≠ 1) (hw.injective_snd h)
  · rw [card_biUnion disjoint_classes]
    have hf (i : Row) : (family i).card = 2^(free i).card := card_cls (data_checks i).1 (data_checks i).2.2
    simp only [hf,mass]
    exact remaining_card allEdges ((congrArg Finset.card cross_eq).symm.trans cross_count) stars_count

end Sarkozy.RecordInduction.UpperPrime.FF.Certificate
