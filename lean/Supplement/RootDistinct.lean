module

public import Supplement.HistoricalKeys

/-! # Counting distinct historical root cylinders

The generating loops record the first and second edge in disjoint fields of the
header. Within each pair the third edge or the two corner bits occupy the last
field. Thus the accepted list has no duplicates. Every key decodes, and the
present edges of a cylinder determine its key, so counting keys counts cylinders.
-/

@[expose] public section

namespace Sarkozy.HistoricalRoots

open Sarkozy.F3Kernel

private theorem columnEdges_nodup (G : Consts) (y : Fin 36) : (columnEdges G y).Nodup :=
  ((List.nodup_finRange 36).map (fun _ _ h => congrArg Prod.fst h)).filter _

private theorem column_of_mem {G : Consts} {y : Fin 36} {e : Edge} (h : e ∈ columnEdges G y) :
    e.2 = y := by
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  rfl

theorem edges_nodup (G : Consts) : (edges G).Nodup :=
  List.nodup_flatMap.mpr ⟨fun y _ => columnEdges_nodup G y,
    (List.nodup_finRange 36).imp fun hn _ ha hb =>
      hn ((column_of_mem ha).symm.trans (column_of_mem hb))⟩

private theorem rank_bound (e : Edge) : edgeRank e < 4096 := by
  have := e.1.isLt
  have := e.2.isLt
  unfold edgeRank
  omega

private theorem header_fields {e f e' f' : Edge} {b b' t t' : ℕ}
    (hb : b < 2) (hb' : b' < 2) (ht : t < 4096) (ht' : t' < 4096)
    (heq : header e b f t = header e' b' f' t') : e = e' ∧ f = f' := by
  have hf := rank_bound f
  have hf' := rank_bound f'
  unfold header at heq
  constructor <;> apply edgeRank_injective <;> omega

private theorem candidate_fields {es : List Edge} {e f : Edge} {k : ℕ}
    (h : k ∈ candidates es e f) : ∃ b < 2, ∃ t < 4096, k = header e b f t := by
  unfold candidates at h
  split at h
  · split at h
    · obtain ⟨g, _, rfl⟩ := List.mem_map.mp h
      exact ⟨0, by decide, _, rank_bound g, rfl⟩
    · split at h
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
        exact ⟨1, by decide, t, (List.mem_range.mp ht).trans (by decide), rfl⟩
      · cases h
  · cases h

private theorem same_candidate {es : List Edge} {e f e' f' : Edge} {k : ℕ}
    (h : k ∈ candidates es e f) (h' : k ∈ candidates es e' f') : e = e' ∧ f = f' := by
  obtain ⟨_, hb, _, ht, hk⟩ := candidate_fields h
  obtain ⟨_, hb', _, ht', hk'⟩ := candidate_fields h'
  exact header_fields hb hb' ht ht' (hk.symm.trans hk')

private theorem candidates_nodup {es : List Edge} (hs : es.Nodup) (e f : Edge) :
    (candidates es e f).Nodup := by
  unfold candidates
  split
  · split
    · apply (hs.filter _).map
      intro g g' hg
      apply edgeRank_injective
      simpa only [header, Nat.add_left_cancel_iff] using hg
    · split
      · apply List.nodup_range.map
        intro i i' hi
        exact Nat.add_left_cancel hi
      · exact List.nodup_nil
  · exact List.nodup_nil

private theorem keysAt_nodup {es : List Edge} (hs : es.Nodup) (G : Consts) (e : Edge) :
    (keysAt G es e).Nodup := by
  apply List.Nodup.filter
  exact List.nodup_flatMap.mpr ⟨fun f _ => candidates_nodup hs e f,
    hs.imp fun hn _ ha hb => hn (same_candidate ha hb).2⟩

theorem keys_nodup (G : Consts) : (keys G).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun e _ => keysAt_nodup (edges_nodup G) G e, ?_⟩
  apply (edges_nodup G).imp
  intro e e' hne k h h'
  obtain ⟨_, _, ha⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨_, _, hb⟩ := List.mem_flatMap.mp (List.mem_filter.mp h').1
  exact hne (same_candidate ha hb).1

theorem keyData_card_eq_length {G : Consts} (hT : G.WellFormedT) :
    (keyData G).card = (keys G).length := by
  have hcs : ((keys G).filterMap (classRoot G)).Nodup :=
    (keys_nodup G).filterMap fun _ _ _ h h' => classRoot_key_injective hT h h' rfl
  have hd := hcs.map_on (f := dec) (by
    intro c hc d hd heq
    obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hc
    obtain ⟨k', _, hk'⟩ := List.mem_filterMap.mp hd
    have hkey := classRoot_key_injective hT hk hk' (congrArg Prod.fst heq)
    subst k'
    exact Option.some.inj (hk.symm.trans hk'))
  rw [keyData, List.toFinset_card_of_nodup hd, List.length_map]
  apply le_antisymm (List.length_filterMap_le _ _)
  by_contra! hlt
  obtain ⟨k, hk, hnone⟩ := List.length_filterMap_lt_length_iff_exists.mp hlt
  obtain ⟨c, hsome⟩ := (mem_keys hT).mp hk
  simp [hnone] at hsome

end Sarkozy.HistoricalRoots
