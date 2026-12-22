module

public import Supplement.SelectedHistogramComplete

/-! The support of the sparse table is exactly the set of buckets occupied by
actual greedy blocks. The count here counts each (part, bucket) once. -/
@[expose] public section
namespace Sarkozy.PaperNumbers.HistogramReplay

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Misc

private theorem stored_positive : ∀ k : Fin 35, (histN k).all (fun e => 0 < e.2.1) = true := by
  decide +kernel

private theorem stored_sorted : ∀ k : Fin 35, ((histN k).map Prod.fst).IsChain (· < ·) := by
  decide +kernel

private theorem physical_head_pos (k : Fin 35) {B : List ℕ} (hB : B ∈ greedyOf k) :
    0 < wd 2 (B.headD 0) := by
  have sub (p : ℕ) (hp : p ∈ B) : p ∈ partList k := by
    rw [← greedyBlocks_flatten binU integerBudget (partList k)]
    exact List.mem_flatten.mpr ⟨B,hB,hp⟩
  have hn := greedyBlocks_ne_nil binU integerBudget binU_le (partList_ne_nil k) B hB
  obtain ⟨p,ps,rfl⟩ := List.exists_cons_of_ne_nil hn
  have hp := (mem_partList.mp (sub p List.mem_cons_self)).1.pos
  change 0 < ⌈(2:ℝ)^95/p⌉₊
  exact Nat.ceil_pos.mpr (div_pos (by norm_num) (by exact_mod_cast hp))

/-- Every listed bucket is realized by a physical block. Every realized
bucket occurs in the public sparse table, including at the endpoints. -/
theorem occupied_iff (k : Fin 35) (b : ℕ) :
    (∃ B ∈ greedyOf k, blockBin binU B = b) ↔ b ∈ (histN k).map Prod.fst := by
  have actual : (∃ B ∈ greedyOf k, blockBin binU B = b) ↔ 0 < histAt k 2 b := by
    rw [← exact_bucket_sums k 2 b (Or.inl rfl),List.sum_pos_iff_exists_pos_nat]
    constructor
    · rintro ⟨B,hB,hb⟩
      exact ⟨_,List.mem_map.mpr ⟨B,List.mem_filter.mpr ⟨hB,by simp [hb]⟩,rfl⟩,physical_head_pos k hB⟩
    · rintro ⟨_,hm,_⟩
      obtain ⟨B,hB,_⟩ := List.mem_map.mp hm
      exact ⟨B,(List.mem_filter.mp hB).1,by simpa using (List.mem_filter.mp hB).2⟩
  rw [actual,histAt,List.sum_pos_iff_exists_pos_nat,List.mem_map]
  constructor
  · rintro ⟨_,hm,hz⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    by_cases hb : e.1 = b
    · exact ⟨e,he,hb⟩
    · simp [hb] at hz
  · rintro ⟨e,he,hb⟩
    refine ⟨_,List.mem_map.mpr ⟨e,he,rfl⟩,?_⟩
    simpa [hb,wsel] using (List.all_eq_true.mp (stored_positive k) e he)

/-- The physical table occupies exactly 9,388 distinct (part, bucket) pairs,
after aggregating over all 4,279,913 greedy blocks. -/
theorem physical_bucket_count :
    (∑ k : Fin 35, ((greedyOf k).map (blockBin binU)).toFinset.card) = 9388 := by
  have he (k : Fin 35) : ((greedyOf k).map (blockBin binU)).toFinset =
      ((histN k).map Prod.fst).toFinset := by
    ext b
    simpa only [List.mem_toFinset,List.mem_map] using occupied_iff k b
  have lengths (k : Fin 35) : ((histN k).map Prod.fst).toFinset.card = (histN k).length := by
    rw [List.toFinset_card_of_nodup, List.length_map]
    exact (List.isChain_iff_pairwise.mp (stored_sorted k)).imp (fun h => Nat.ne_of_lt h)
  simp_rw [he,lengths]
  decide +kernel

end Sarkozy.PaperNumbers.HistogramReplay
