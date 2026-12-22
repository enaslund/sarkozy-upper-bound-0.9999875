module

public import Supplement.SelectedHistogramFirstThirtyParts
public import Supplement.SelectedHistogramPart30
public import Supplement.SelectedHistogramPart31
public import Supplement.SelectedHistogramPart32
public import Supplement.SelectedHistogramPart33
public import Supplement.SelectedHistogramPart34

/-! Both histogram weights for every physical part of the selected prime partition. -/
@[expose] public section
namespace Sarkozy.PaperNumbers.HistogramReplay

open Sarkozy.RecordInduction.Selected.StagePrice
open HistLogs

/-- Replay both degree comparisons in all 35 parts. -/
theorem check_all_parts : check binWeight = true := by
  rw [← checkParts_all]
  exact checkParts_succ
    (checkParts_succ
      (checkParts_succ
        (checkParts_succ
          (checkParts_succ check_first_thirty_parts Part30.check_part_30)
          Part31.check_part_31)
        Part32.check_part_32)
      Part33.check_part_33)
    Part34.check_part_34

private theorem block_count_of_entries {k count : ℕ} {xs : List Entry}
    (h : entries binWeight k = xs) (size : xs.length = count) :
    (greedyOf k).length = count := by
  rw [← h] at size
  simpa only [entries, List.length_map, primeList_eq, greedyOf, funext binU_eq_binWeight] using size

private def counts : Fin 35 → ℕ := ![1623, 1763, 1516, 397, 2073, 4743, 5693, 6708,
      7952, 9608, 11303, 13317, 16166, 19097, 22517, 26870,
      32323, 38106, 44916, 54085, 64634, 76200, 89850, 108058,
      129512, 152792, 180140, 214017, 260253, 306966, 362165, 427186,
      514436, 618488, 454440]

private theorem part_receipts (k : Fin 35) :
    (∀ d b, entrySum (entries binWeight k) d b = histAt k d b) ∧
    (greedyOf k).length = counts k := by
  fin_cases k
  exacts
    [⟨PartZero.entrySum_eq, block_count_of_entries PartZero.entries_eq PartZero.block_count⟩,
     ⟨PartOne.entrySum_eq, block_count_of_entries PartOne.entries_eq PartOne.block_count⟩,
     ⟨Part2.entrySum_eq, block_count_of_entries Part2.entries_eq Part2.block_count⟩,
     ⟨Part3.entrySum_eq, block_count_of_entries Part3.entries_eq Part3.block_count⟩,
     ⟨Part4.entrySum_eq, block_count_of_entries Part4.entries_eq Part4.block_count⟩,
     ⟨Part5.entrySum_eq, block_count_of_entries Part5.entries_eq Part5.block_count⟩,
     ⟨Part6.entrySum_eq, block_count_of_entries Part6.entries_eq Part6.block_count⟩,
     ⟨Part7.entrySum_eq, block_count_of_entries Part7.entries_eq Part7.block_count⟩,
     ⟨Part8.entrySum_eq, block_count_of_entries Part8.entries_eq Part8.block_count⟩,
     ⟨Part9.entrySum_eq, block_count_of_entries Part9.entries_eq Part9.block_count⟩,
     ⟨Part10.entrySum_eq, block_count_of_entries Part10.entries_eq Part10.block_count⟩,
     ⟨Part11.entrySum_eq, block_count_of_entries Part11.entries_eq Part11.block_count⟩,
     ⟨Part12.entrySum_eq, block_count_of_entries Part12.entries_eq Part12.block_count⟩,
     ⟨Part13.entrySum_eq, block_count_of_entries Part13.entries_eq Part13.block_count⟩,
     ⟨Part14.entrySum_eq, block_count_of_entries Part14.entries_eq Part14.block_count⟩,
     ⟨Part15.entrySum_eq, block_count_of_entries Part15.entries_eq Part15.block_count⟩,
     ⟨Part16.entrySum_eq, block_count_of_entries Part16.entries_eq Part16.block_count⟩,
     ⟨Part17.entrySum_eq, block_count_of_entries Part17.entries_eq Part17.block_count⟩,
     ⟨Part18.entrySum_eq, block_count_of_entries Part18.entries_eq Part18.block_count⟩,
     ⟨Part19.entrySum_eq, block_count_of_entries Part19.entries_eq Part19.block_count⟩,
     ⟨Part20.entrySum_eq, block_count_of_entries Part20.entries_eq Part20.block_count⟩,
     ⟨Part21.entrySum_eq, block_count_of_entries Part21.entries_eq Part21.block_count⟩,
     ⟨Part22.entrySum_eq, block_count_of_entries Part22.entries_eq Part22.block_count⟩,
     ⟨Part23.entrySum_eq, block_count_of_entries Part23.entries_eq Part23.block_count⟩,
     ⟨Part24.entrySum_eq, block_count_of_entries Part24.entries_eq Part24.block_count⟩,
     ⟨Part25.entrySum_eq, block_count_of_entries Part25.entries_eq Part25.block_count⟩,
     ⟨Part26.entrySum_eq, block_count_of_entries Part26.entries_eq Part26.block_count⟩,
     ⟨Part27.entrySum_eq, block_count_of_entries Part27.entries_eq Part27.block_count⟩,
     ⟨Part28.entrySum_eq, block_count_of_entries Part28.entries_eq Part28.block_count⟩,
     ⟨Part29.entrySum_eq, block_count_of_entries Part29.entries_eq Part29.block_count⟩,
     ⟨Part30.entrySum_eq, block_count_of_entries Part30.entries_eq Part30.block_count⟩,
     ⟨Part31.entrySum_eq, block_count_of_entries Part31.entries_eq Part31.block_count⟩,
     ⟨Part32.entrySum_eq, block_count_of_entries Part32.entries_eq Part32.block_count⟩,
     ⟨Part33.entrySum_eq, block_count_of_entries Part33.entries_eq Part33.block_count⟩,
     ⟨Part34.entrySum_eq, block_count_of_entries Part34.entries_eq Part34.block_count⟩]

/-- For either degree, the actual greedy blocks give exactly the published sum
in every bucket. This includes the buckets omitted from the sparse table. -/
theorem exact_bucket_sums (k : Fin 35) (d b : ℕ) (hd : d = 2 ∨ d = 3) :
    (((greedyOf k).filter fun B => PartVLaws.blockBin binU B = b).map fun B =>
      Misc.wd d (B.headD 0)).sum = histAt k d b := by
  refine Eq.trans ?_ ((part_receipts k).1 d b)
  rw [entries, primeList_eq, ← funext binU_eq_binWeight]
  change _ = entrySum ((greedyOf k).map _) d b
  induction greedyOf k with
  | nil => rfl
  | cons B Bs ih =>
    by_cases hb : PartVLaws.blockBin binU B = b <;> rcases hd with rfl | rfl <;>
      simpa [entrySum, blockEntry, bucket_eq, hb, wsel, wd_eq] using ih

/-- Every one of the 35 selected intervals contains a prime in class 3
modulo 4. Its greedy list consequently contains no empty block. -/
theorem partList_ne_nil (k : Fin 35) : partList k ≠ [] := by
  have size : ∀ j : Fin 35, 1 < counts j := by decide +kernel
  intro empty
  have eq := (part_receipts k).2
  simp [greedyOf,empty,PartV.greedyBlocks,PartV.greedyAux] at eq
  exact (size k).ne eq

/-- Number of actual greedy blocks across the selected parts. -/
theorem physical_block_count : (∑ k : Fin 35, (greedyOf k).length) = 4279913 := by
  calc
    _ = ∑ k : Fin 35, counts k := Finset.sum_congr rfl fun k _ => (part_receipts k).2
    _ = _ := by decide +kernel

/-- The published histogram bounds for the greedy blocks of the actual selected primes. -/
theorem physical_histogram : HistogramClaim := by
  intro k hk d hd b _
  exact (exact_bucket_sums ⟨k, hk⟩ d b hd).le

end Sarkozy.PaperNumbers.HistogramReplay
