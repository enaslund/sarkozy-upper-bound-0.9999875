module

public import Supplement.SelectedUpperFL21CylinderGeometry
public import Supplement.SelectedUpperFL21CylinderTotals
public import Supplement.SelectedUpperFL21CylinderGroups0
public import Supplement.SelectedUpperFL21CylinderGroups1
public import Supplement.SelectedUpperFL21CylinderGroups2
public import Supplement.SelectedUpperFL21CylinderGroups3
public import Supplement.SelectedUpperFL21CylinderGroups4
public import Supplement.SelectedUpperFL21CylinderGroups5
public import Supplement.SelectedUpperFL21CylinderGroups6
public import Supplement.SelectedUpperFL21CylinderGroups7
public import Supplement.SelectedUpperFL21CylinderGroups8
public import Supplement.SelectedUpperFL21CylinderGroups9
public import Supplement.SelectedUpperFL21CylinderGroups10

/-! The FL21 mask rows give pairwise disjoint physical cylinders of combined mass
2⁹⁶−2173. The other 2173 subgraphs are exactly the stars and the empty graph. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber.FL21

open Finset Sarkozy.Extraction Sarkozy.ExtractionK

set_option synthInstance.maxSize 8192
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem groups (k : Idx) : GroupSound k := by
  fin_cases k
  · exact group00
  · exact group01
  · exact group02
  · exact group03
  · exact group04
  · exact group05
  · exact group06
  · exact group07
  · exact group08
  · exact group09
  · exact group10
  · exact group11
  · exact group12
  · exact group13
  · exact group14
  · exact group15
  · exact group16
  · exact group17
  · exact group18
  · exact group19
  · exact group20
  · exact group21
  · exact group22
  · exact group23
  · exact group24
  · exact group25
  · exact group26
  · exact group27
  · exact group28
  · exact group29
  · exact group30
  · exact group31
  · exact group32
  · exact group33
  · exact group34
  · exact group35
  · exact group36
  · exact group37
  · exact group38
  · exact group39
  · exact group40
  · exact group41
  · exact group42
  · exact group43
  · exact group44
  · exact group45
  · exact group46
  · exact group47
  · exact group48
  · exact group49
  · exact group50
  · exact group51
  · exact group52
  · exact group53
  · exact group54
  · exact group55
  · exact group56
  · exact group57
  · exact group58
  · exact group59
  · exact group60
  · exact group61
  · exact group62
  · exact group63
  · exact group64
  · exact group65
  · exact group66
  · exact group67
  · exact group68
  · exact group69
  · exact group70
  · exact group71
  · exact group72
  · exact group73
  · exact group74
  · exact group75
  · exact group76
  · exact group77
  · exact group78
  · exact group79
  · exact group80
  · exact group81
  · exact group82
  · exact group83
  · exact group84
  · exact group85
  · exact group86
  · exact group87
  · exact group88
  · exact group89
  · exact group90
  · exact group91
  · exact group92
  · exact group93
  · exact group94
  · exact group95

theorem row_sound (i : Row) : RowSound i.1 (data i) := (groups i.1).1 i.2

private theorem bit_conflict (a b : ℕ) (ha : a < 2^96) (hn : a &&& b ≠ 0) :
    ∃ k : Idx, a.testBit k ∧ b.testBit k := by
  have hk : (a &&& b).log2 < 96 := (Nat.log2_lt hn).mpr (Nat.and_le_left.trans_lt ha)
  refine ⟨⟨(a &&& b).log2,hk⟩,?_⟩
  simpa only [Nat.testBit_and,Bool.and_eq_true] using Nat.testBit_log2 hn

private theorem conflicts (i j : Row) (hne : i≠j) :
    ∃ k : Idx, (pos (data i) k ∧ neg (data j) k) ∨ (pos (data j) k ∧ neg (data i) k) := by
  rcases i with ⟨g,i⟩
  rcases j with ⟨b,j⟩
  have hi := row_sound ⟨g,i⟩
  have hj := row_sound ⟨b,j⟩
  rcases lt_trichotomy g b with hl|he|hr
  · exact ⟨g,Or.inl ⟨hi.1,hj.2.1 _ hl⟩⟩
  · subst b
    have h := (groups g).2 i j (fun h => hne (h ▸ rfl))
    rcases h with h|h
    · obtain ⟨k,hk⟩ := bit_conflict _ _ hi.2.2.1 h
      exact ⟨k,Or.inl hk⟩
    · obtain ⟨k,hk⟩ := bit_conflict _ _ hj.2.2.1 h
      exact ⟨k,Or.inr hk⟩
  · exact ⟨b,Or.inr ⟨hj.1,hi.2.1 _ hr⟩⟩

theorem disjoint_classes : (↑(univ : Finset Row) : Set Row).PairwiseDisjoint family := by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro S hSi hSj
  obtain ⟨k,hk|hk⟩ := conflicts i j hij
  · exact (mem_sdiff.mp ((mem_cls.mp hSj).2 ((mem_cls.mp hSi).1 ((edge_mem _ k).mpr hk.1)))).2 ((edge_mem _ k).mpr hk.2)
  · exact (mem_sdiff.mp ((mem_cls.mp hSi).2 ((mem_cls.mp hSj).1 ((edge_mem _ k).mpr hk.1)))).2 ((edge_mem _ k).mpr hk.2)

set_option synthInstance.maxSize 8192 in
private theorem stars_count : 1+allEdges.card + ∑ j : Site, (2^rowDeg allEdges j-1-rowDeg allEdges j) +
    ∑ j : Site, (2^colDeg allEdges j-1-colDeg allEdges j) = 2173 := by decide +kernel

private theorem partition_of_counts {I U : Type*} [Fintype I] [Fintype U] [DecidableEq U]
    (T : Finset (U × U)) (f : I → Finset (Finset (U × U))) (n : I → ℕ)
    (hsub : ∀ i, f i ⊆ nonstars T) (hdis : (↑(univ : Finset I) : Set I).PairwiseDisjoint f)
    (hcount : ∀ i, (f i).card = n i) (hmass : ∑ i, n i = 2^96-2173)
    (hc : T.card=96) (hst : 1 + T.card + ∑ j : U, (2^rowDeg T j-1-rowDeg T j) +
      ∑ j : U, (2^colDeg T j-1-colDeg T j) = 2173) :
    univ.biUnion f = nonstars T := by
  apply eq_of_subset_of_card_le
  · exact biUnion_subset.mpr fun i _ => hsub i
  · rw [card_biUnion hdis]
    simp only [hcount,hmass]
    have h := card_nonstars_add T
    rw [hst,hc] at h
    omega

theorem exhaustive : univ.biUnion family = nonstars allEdges := by
  apply partition_of_counts allEdges family (fun i => 2^(countAlive (data i))) _ disjoint_classes _
    mass ((congrArg Finset.card cross_eq).symm.trans (cross_count .fl)) stars_count
  · intro i S hSi
    obtain ⟨hP,hA⟩ := mem_cls.mp hSi
    have hw := witness i (row_sound i)
    apply mem_nonstars.mpr
    refine ⟨hA.trans sdiff_subset,isNonstar_iff.mpr ⟨(W (data i)) 0,hP (hw.mem 0),(W (data i)) 1,hP (hw.mem 1),?_,?_⟩⟩
    · exact fun h => (by decide : (0:Fin 2) ≠ 1) (hw.injective_fst h)
    · exact fun h => (by decide : (0:Fin 2) ≠ 1) (hw.injective_snd h)
  · intro i
    have h := class_data i (row_sound i)
    change (cls allEdges _ _).card = _
    rw [card_cls h.1 h.2.2]
    change 2^(F (data i)).card = _
    rw [free_edges,count_edges]
    rfl

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber.FL21
