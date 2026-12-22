module

public import Sarkozy.F3Kernel.ChainCoverage
public import Sarkozy.F3Kernel.CertificateData.LL20
public import Sarkozy.F3Kernel.CertificateData.LL22

/-! # Reusing the exhaustive root enumeration for the historical split trees

The old and historical trees may split the free edges differently. A root header fixes
its whole cylinder before any split or leaf price is read. The two closed theorems below
identify the root headers of the existing checked certificates with *all* compressed
root cylinders. A new accepted refinement covering these same keys covers every
nonstar, regardless of its leaf count, its prices, or its chunk boundaries.
-/

@[expose] public section

namespace Sarkozy.HistoricalRoots

open Finset Sarkozy.Extraction Sarkozy.F3Kernel

/-- The root cylinders specified by the headers alone, before reading any leaf records. -/
def rootData (G : Consts) (cs : List CertificateChunk) :=
  (((chunksKeys cs).filterMap (classRoot G)).map dec).toFinset

theorem mem_rootData {G : Consts} {cs : List CertificateChunk} {d} :
    d ∈ rootData G cs ↔ ∃ k ∈ chunksKeys cs, ∃ c, classRoot G k = some c ∧ dec c = d := by
  simp only [rootData, List.mem_toFinset, List.mem_map, List.mem_filterMap]
  constructor
  · rintro ⟨c, ⟨k, hk, hc⟩, rfl⟩
    exact ⟨k, hk, c, hc, rfl⟩
  · rintro ⟨k, hk, c, hc, rfl⟩
    exact ⟨c, ⟨k, hk, hc⟩, rfl⟩

theorem family_eq_union (G : Consts) (cs : List CertificateChunk) :
    chunksFamily G cs = (rootData G cs).biUnion (fun d => cls (decT G.ET) d.1 d.2) := by
  induction cs with
  | nil => simp [chunksFamily, rootData, chunksKeys]
  | cons c cs ih =>
    simp only [chunksFamily, ih, rootData, chunksKeys, List.filterMap_append, List.map_append,
      List.toFinset_append, union_biUnion, rootFamily, rootCyls]

theorem family_eq_nonstars {G : Consts} (hM : MatrixWord G.EM) (hT : G.WellFormedT)
    (hG : G.Coherent) {last : ℕ} {cs : List CertificateChunk} (h : ChunksAccepted G last cs)
    (hm : chunksMass cs = nonstarMass (decT G.ET)) :
    chunksFamily G cs = nonstars (decT G.ET) := by
  apply eq_of_subset_of_card_le (chunksFamily_subset_nonstars G hT cs)
  rw [← chunks_mass_card hM hT hG h, hm, card_nonstars_eq_mass]

/-- An exhaustive set of accepted root headers contains each canonical datum. For
the reverse inclusion it suffices to test the particular subset consisting of the
present edges of the datum: exact disjointness identifies its unique cylinder. -/
theorem roots_eq_compressed {G : Consts} (hT : G.WellFormedT) {cs : List CertificateChunk}
    (hfull : chunksFamily G cs = nonstars (decT G.ET)) :
    rootData G cs = compressedPartition edgeRank (decT G.ET) := by
  have hsub : rootData G cs ⊆ compressedPartition edgeRank (decT G.ET) := by
    intro d hd
    obtain ⟨_, _, _, hc, rfl⟩ := mem_rootData.mp hd
    exact classRoot_mem_compressedPartition hT hc
  have hp := isExactPartition_compressedPartition edgeRank
    (Ex := decT G.ET) edgeRank_injective.injOn
  apply Subset.antisymm hsub
  intro d hd
  have hv := hp.1 d hd
  have hself : d.1 ∈ cls (decT G.ET) d.1 d.2 :=
    mem_cls.mpr ⟨Subset.rfl, subset_sdiff.mpr ⟨hv.1, hv.2.2⟩⟩
  have hns : d.1 ∈ nonstars (decT G.ET) := hp.2.2 ▸ mem_biUnion.mpr ⟨d, hd, hself⟩
  rw [← hfull, family_eq_union] at hns
  obtain ⟨e, he, hmem⟩ := mem_biUnion.mp hns
  by_contra h
  have hne : d ≠ e := fun hde => h (hde ▸ he)
  exact disjoint_left.mp (hp.2.1 hd (hsub he) hne) hself hmem

theorem LL20_roots_eq_compressed :
    rootData LL20 CertificateData.LL20.chunks = compressedPartition edgeRank (decT LL20.ET) :=
  roots_eq_compressed LL20_wellFormedT (family_eq_nonstars LL20_matrixWordM LL20_wellFormedT
    LL20_coherent CertificateData.LL20.accepted (CertificateData.LL20.mass.trans LL20_nonstarMass.symm))

theorem LL22_roots_eq_compressed :
    rootData LL22 CertificateData.LL22.chunks = compressedPartition edgeRank (decT LL22.ET) :=
  roots_eq_compressed LL22_wellFormedT (family_eq_nonstars LL22_matrixWordM LL22_wellFormedT
    LL22_coherent CertificateData.LL22.accepted (CertificateData.LL22.mass.trans LL22_nonstarMass.symm))

/-- Header inclusion suffices: a complete accepted forest cannot add another disjoint
nonstar cylinder. The new checker still validates each split and every leaf. -/
theorem replacement_family {G : Consts} (hT : G.WellFormedT) {ref cs : List CertificateChunk}
    (href : rootData G ref = compressedPartition edgeRank (decT G.ET))
    (hkeys : ∀ k ∈ chunksKeys ref, k ∈ chunksKeys cs) :
    chunksFamily G cs = nonstars (decT G.ET) := by
  have hsub : rootData G ref ⊆ rootData G cs := by
    intro d hd
    obtain ⟨k, hk, c, hc, he⟩ := mem_rootData.mp hd
    exact mem_rootData.mpr ⟨k, hkeys k hk, c, hc, he⟩
  apply Subset.antisymm (chunksFamily_subset_nonstars G hT cs)
  rw [family_eq_union, ← (isExactPartition_compressedPartition edgeRank
    (Ex := decT G.ET) edgeRank_injective.injOn).2.2, ← href]
  intro S hS
  obtain ⟨d, hd, hmem⟩ := mem_biUnion.mp hS
  exact mem_biUnion.mpr ⟨d, hsub hd, hmem⟩

theorem replacement_partition {G : Consts} (hT : G.WellFormedT) {ref cs : List CertificateChunk}
    (href : rootData G ref = compressedPartition edgeRank (decT G.ET))
    (hkeys : ∀ k ∈ chunksKeys ref, k ∈ chunksKeys cs) {last : ℕ} (h : ChunksAccepted G last cs) :
    IsExactPartition (decT G.ET) ((chunksLeaves G last cs).map dec).toFinset
      (nonstars (decT G.ET)) :=
  replacement_family hT href hkeys ▸ (chunks_tiling hT h).isExactPartition

end Sarkozy.HistoricalRoots
