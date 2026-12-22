module

public import Supplement.RootEnumeration

/-! # Enumerating both kinds of historical root headers on the physical cross graph

A root consists either of a first edge and two arms, or of a first edge, a
disjoint edge and two corner bits. We generate only these candidates and let the
original mask checker decide the corners. Every accepted key appears in this
finite list. Together with the checked reference enumeration this makes the list
an exhaustive index for running independently generated historical split trees.
-/

@[expose] public section

namespace Sarkozy.HistoricalRoots

open Finset Sarkozy.F3Kernel Sarkozy.Extraction

abbrev Edge := Fin 36 × Fin 36

/-- Column-major order of the actual cross edges used in the tree files. -/
def columnEdges (G : Consts) (y : Fin 36) : List Edge :=
  ((List.finRange 36).map fun x => (x, y)).filter fun e => G.ET.testBit (edgeRank e)

def edges (G : Consts) : List Edge :=
  (List.finRange 36).flatMap (columnEdges G)

@[simp] theorem mem_edges {G : Consts} {e : Edge} : e ∈ edges G ↔ e ∈ decT G.ET := by
  rcases e with ⟨x, y⟩
  simp [edges, columnEdges, decT, edgeRank]

def header (e : Edge) (kind : ℕ) (f : Edge) (third : ℕ) : ℕ :=
  ((edgeRank e * 2 + kind) * 4096 + edgeRank f) * 4096 + third

private theorem unpack (k : ℕ) :
    ((Nat.shiftRight k 25 * 2 + Nat.land (Nat.shiftRight k 24) 1) * 4096 +
      Nat.land (Nat.shiftRight k 12) 4095) * 4096 + Nat.land k 4095 = k := by
  change (((k >>> 25) * 2 + ((k >>> 24) &&& (2 ^ 1 - 1))) * 4096 +
    ((k >>> 12) &&& (2 ^ 12 - 1))) * 4096 + (k &&& (2 ^ 12 - 1)) = k
  simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  omega

/-- Candidate headers for a pair of present edges in their required order. -/
def candidates (es : List Edge) (e f : Edge) : List ℕ :=
  if edgeRank e < edgeRank f then
    if f.1 = e.1 then
      (es.filter (fun g => decide (g.2 = e.2 ∧ edgeRank e < edgeRank g))).map
        (fun g => header e 0 f (edgeRank g))
    else if e.2 ≠ f.2 then
      (List.range 4).map (header e 1 f)
    else []
  else []

def keysAt (G : Consts) (es : List Edge) (e : Edge) : List ℕ :=
  (es.flatMap (candidates es e)).filter fun k => (classRoot G k).isSome

def keys (G : Consts) : List ℕ :=
  let es := edges G
  es.flatMap (keysAt G es)

def columnCount (G : Consts) (y : Fin 36) : ℕ :=
  ((columnEdges G y).flatMap (keysAt G (edges G))).length

theorem keyCount_by_column (G : Consts) :
    (keys G).length = ((List.finRange 36).map (columnCount G)).sum := by
  change (((List.finRange 36).flatMap (columnEdges G)).flatMap (keysAt G (edges G))).length = _
  rw [List.flatMap_assoc, List.length_flatMap]
  rfl

theorem mem_keys {G : Consts} (hT : G.WellFormedT) {k : ℕ} :
    k ∈ keys G ↔ ∃ c, classRoot G k = some c := by
  constructor
  · intro hk
    obtain ⟨_, _, he⟩ := List.mem_flatMap.mp hk
    exact Option.isSome_iff_exists.mp (List.mem_filter.mp he).2
  · rintro ⟨c, hc⟩
    have valid := (classRoot_compressed hT hc).1.1
    have hk : (classRoot G k).isSome := by simp [hc]
    by_cases hb : Nat.land (Nat.shiftRight k 24) 1 = 0
    · obtain ⟨t⟩ := classRoot_B_key_parts hT hb hc
      have hpres : ∀ d ∈ ({t.e, t.f, t.g} : Finset Edge), d ∈ edges G := by
        intro d hd
        exact mem_edges.mpr (valid (t.present ▸ hd))
      refine List.mem_flatMap.mpr ⟨t.e, hpres _ (by simp), List.mem_filter.mpr ⟨?_, hk⟩⟩
      refine List.mem_flatMap.mpr ⟨t.f, hpres _ (by simp), ?_⟩
      rw [candidates, ite_eq_left t.rankF, ite_eq_left t.armF.2]
      refine List.mem_map.mpr ⟨t.g, List.mem_filter.mpr ⟨hpres _ (by simp),
        decide_eq_true ⟨t.armG.2, t.rankG⟩⟩, ?_⟩
      simpa only [header, t.firstKey, t.secondKey, t.thirdKey, hb] using unpack k
    · obtain ⟨t⟩ := classRoot_A_key_parts hT hb hc
      have hf := mem_filter.mp t.next.1
      have hlt : edgeRank t.e < edgeRank t.f :=
        lt_of_le_of_ne (t.first.2 _ hf.1) (fun he => hf.2.1 (congrArg Prod.fst (edgeRank_injective he)))
      refine List.mem_flatMap.mpr ⟨t.e, mem_edges.mpr (valid t.first.1), List.mem_filter.mpr ⟨?_, hk⟩⟩
      refine List.mem_flatMap.mpr ⟨t.f, mem_edges.mpr (valid hf.1), ?_⟩
      rw [candidates, ite_eq_left hlt, ite_eq_right (Ne.symm hf.2.1), ite_eq_left hf.2.2]
      refine List.mem_map.mpr ⟨_, List.mem_range.mpr t.thirdBound, ?_⟩
      simpa only [header, t.firstKey, t.secondKey, key_kind_one hb] using unpack k

/-- The mathematical cylinder indexed by each generated key. -/
def keyData (G : Consts) := (((keys G).filterMap (classRoot G)).map dec).toFinset

theorem keyData_eq_compressed {G : Consts} (hT : G.WellFormedT) {ref : List CertificateChunk}
    (href : rootData G ref = compressedPartition edgeRank (decT G.ET)) :
    keyData G = compressedPartition edgeRank (decT G.ET) := by
  apply Subset.antisymm
  · intro d hd
    obtain ⟨c, hmem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    obtain ⟨_, _, hc⟩ := List.mem_filterMap.mp hmem
    exact classRoot_mem_compressedPartition hT hc
  · intro d hd
    obtain ⟨k, _, c, hc, rfl⟩ := mem_rootData.mp (href ▸ hd)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, List.mem_filterMap.mpr
      ⟨k, (mem_keys hT).mpr ⟨c, hc⟩, hc⟩, rfl⟩)

theorem LL20_keys_partition :
    IsExactPartition (decT LL20.ET) (keyData LL20) (nonstars (decT LL20.ET)) :=
  keyData_eq_compressed LL20_wellFormedT LL20_roots_eq_compressed ▸
    isExactPartition_compressedPartition edgeRank edgeRank_injective.injOn

theorem LL22_keys_partition :
    IsExactPartition (decT LL22.ET) (keyData LL22) (nonstars (decT LL22.ET)) :=
  keyData_eq_compressed LL22_wellFormedT LL22_roots_eq_compressed ▸
    isExactPartition_compressedPartition edgeRank edgeRank_injective.injOn

end Sarkozy.HistoricalRoots
