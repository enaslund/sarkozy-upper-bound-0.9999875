module

public import Supplement.SelectedMiddleL21CoverData

/-! Kernel verification of all 66 witness rectangles and their exact coverage
of the nonstar family. Coverage follows from disjointness and cardinalities. -/
@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRoot.L21
open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem edge_injective : Function.Injective edge := by decide +kernel

private theorem mem_set (b : ℕ) (j : Fin 12) : edge j ∈ edgeSet b ↔ b.testBit j.val := by
  simp only [edgeSet,mem_image,indices,mem_filter,mem_univ,true_and,edge_injective.eq_iff,exists_eq_right]

private theorem mask_subset (b : ℕ) : edgeSet b ⊆ cut.crossPairs := by
  rw [physical_edges]
  exact image_subset_image (subset_univ _)

theorem valid (i : Fin 66) : IsClassDatum cut.crossPairs (P i,A i) := by
  refine ⟨mask_subset _,mask_subset _,?_⟩
  have h : ∀ j : Fin 66, ∀ k : Fin 12, (row j).present.testBit k.val → ¬(row j).absent.testBit k.val := by decide +kernel
  rw [disjoint_left]
  intro e he
  obtain ⟨k,hk,rfl⟩ := mem_image.mp he
  exact fun h' => h i k ((mem_filter.mp hk).2) ((mem_set _ _).mp h')

theorem witnesses (i : Fin 66) : IsWitness cut.crossPairs (P i) (A i) (witness i) := by
  constructor <;> revert i <;> decide +kernel

theorem covers (i : Fin 66) : IsCover cut.crossPairs (P i) (A i) (witness i) (X i) (Z i) := by
  constructor <;> revert i <;> decide +kernel

theorem acyclic (i : Fin 66) : IsAcyclicWitness (witnessIdx (P i) (witness i)) := by
  have hd : ∀ j : Fin 66, ∀ k : Fin 2, (k,k) ∈ witnessIdx (P j) (witness j) := by decide +kernel
  apply (isAcyclicWitness_iff (hd i)).mpr
  revert i
  decide +kernel

theorem exponents : ∀ i : Fin 66, cmpEx cut.halfGraph (free i) (witV (witness i)) (witW (witness i))
    (X i) (Z i) = (row i).exponent := by decide +kernel

private def avQ (n : ℕ) : ℚ := (2^(n+1)-1)/(n+1)

private noncomputable def occupation (i : Fin 66) : ℚ :=
  let F := free i
  let U := univ \ (witV (witness i) ∪ X i)
  let T := univ \ (witW (witness i) ∪ Z i)
  (∑ a ∈ X i, (2:ℚ)^cmpHx F a * avQ (nbrCount cut.halfGraph (X i) a)) +
    (∑ a ∈ U, (2:ℚ)^(cmpHx F a + (rowsDeg0 cut.halfGraph a-nbrCount cut.halfGraph U a)) * avQ (nbrCount cut.halfGraph U a)) +
    (∑ a ∈ Z i, (2:ℚ)^cmpHz F a * avQ (nbrCount cut.halfGraph (Z i) a)) +
    (∑ a ∈ T, (2:ℚ)^(cmpHz F a + (rowsDeg0 cut.halfGraph a-nbrCount cut.halfGraph T a)) * avQ (nbrCount cut.halfGraph T a))

theorem row_cost (i : Fin 66) : cmpOc cut.halfGraph (free i) (witV (witness i)) (witW (witness i))
    (X i) (Z i) ≤ (row i).cost := by
  have h : ∀ j : Fin 66, occupation j ≤ (row j).cost := by decide +kernel
  have hr : ((occupation i : ℚ):ℝ) ≤ (row i).cost := by exact_mod_cast h i
  push_cast [occupation,avQ] at hr
  simpa only [cmpOc,av] using hr

theorem costs (i : Fin 66) : cmpOc cut.halfGraph (free i) (witV (witness i)) (witW (witness i))
    (X i) (Z i) ≤ 64 := by
  have h : ∀ j : Fin 66, (row j).cost ≤ 64 := by decide +kernel
  exact (row_cost i).trans (by exact_mod_cast h i)

private theorem conflict : ∀ i j : Fin 66, i ≠ j →
    ∃ k : Fin 12, ((row i).present.testBit k.val ∧ (row j).absent.testBit k.val) ∨
      ((row j).present.testBit k.val ∧ (row i).absent.testBit k.val) := by decide +kernel

noncomputable def box (i : Fin 66) := cls cut.crossPairs (P i) (A i)

theorem boxes_disjoint (i j : Fin 66) (h : i ≠ j) : Disjoint (box i) (box j) := by
  rw [disjoint_left]
  intro S hi hj
  obtain ⟨k,hk|hk⟩ := conflict i j h
  · exact (mem_sdiff.mp ((mem_cls.mp hj).2 ((mem_cls.mp hi).1 ((mem_set _ _).mpr hk.1)))).2 ((mem_set _ _).mpr hk.2)
  · exact (mem_sdiff.mp ((mem_cls.mp hi).2 ((mem_cls.mp hj).1 ((mem_set _ _).mpr hk.1)))).2 ((mem_set _ _).mpr hk.2)

private theorem cardinal {a b c : ℕ} (h : a+b=2^c) (hb : b=25) (hc : c=12) : a=4071 := by
  subst b; subst c; omega

theorem exact_cover : univ.biUnion box = nonstars cut.crossPairs := by
  have hdisj : (↑(univ : Finset (Fin 66)) : Set (Fin 66)).PairwiseDisjoint box :=
    fun i _ j _ h => boxes_disjoint i j h
  have hcard := card_nonstars_add cut.crossPairs
  have hstar : 1 + cut.crossPairs.card + ∑ j : Half,(2^rowDeg cut.crossPairs j-1-rowDeg cut.crossPairs j) +
      ∑ k : Half,(2^colDeg cut.crossPairs k-1-colDeg cut.crossPairs k) = 25 := by decide +kernel
  have hns := cardinal hcard hstar (show cut.crossPairs.card=12 by decide +kernel)
  apply eq_of_subset_of_card_le
  · intro S hS
    obtain ⟨i,_,hS⟩ := mem_biUnion.mp hS
    have hh := mem_cls.mp hS
    refine mem_nonstars.mpr ⟨hh.2.trans sdiff_subset,?_⟩
    have hw := witnesses i
    exact isNonstar_iff.mpr ⟨witness i 0,hh.1 (hw.mem 0),witness i 1,hh.1 (hw.mem 1),
      fun he => Fin.zero_ne_one (hw.injective_fst he),fun he => Fin.zero_ne_one (hw.injective_snd he)⟩
  · rw [card_biUnion hdisj]
    have hsum : ∑ i : Fin 66,2^(free i).card = 4071 := by decide +kernel
    have hc (i : Fin 66) : (box i).card = 2^(free i).card := card_cls (valid i).1 (valid i).2.2
    exact (le_of_eq hns).trans (hsum ▸ le_of_eq (sum_congr rfl fun i _ => (hc i).symm))

end Sarkozy.RecordInduction.MiddleRoot.L21
