module

public import Supplement.SelectedHistogramPrimePartZeroData

/-! All prime labels in the first count bin intersecting partition part zero. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.FirstBin

open Masks Prefix Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

/-- Primality bits for successive groups of 64 residue-three candidates, least
significant bit first. The final row stops at the count-bin endpoint. -/
def rows : List Row := PrimePartZero.rows 0

theorem rows_checked : Masks.check 19951587 (Nat.factorialBinarySplitting 4800) rows := by
  decide +kernel

theorem span_eq : span rows = 4942 := by decide +kernel

def primes : List ℕ := decode 19951587 rows

theorem primes_eq : primes = ((List.range' 19951587 4942 4).filter fun p => p.Prime) := by
  rw [← span_eq]
  exact decode_primes _ 4800 _ (by decide) (by decide) (by rw [span_eq]; decide +kernel) rows_checked

theorem suffix_exists : ∃ tail, primeList 0 = primes ++ tail := by
  have h : partE 1 / 4 - partE 0 / 4 = 4942 + 446501 := by decide +kernel
  have hs : 4*(partE 0 / 4)+3 = 19951587 := by decide +kernel
  unfold primeList
  rw [show 0+1 = 1 by rfl,h,hs,← List.range'_append,List.filter_append,← primes_eq]
  exact ⟨_,rfl⟩

theorem primes_count : primes.length = 556 := by decide +kernel

private theorem weight_eq (p : ℕ) (hp : p ∈ primes) : binWeight p = 18482581011223 := by
  rw [primes_eq] at hp
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp (List.mem_filter.mp hp).1
  have hlow : binE 174 = 19951402 := by decide +kernel
  have hhigh : binE (174+1) = 19971354 := by decide +kernel
  unfold binWeight
  rw [upperIndex_of_interval (i := 174) (by unfold XCh; omega) (by decide) (by omega) (by omega)]
  decide +kernel

def blocks : List (List ℕ) := (greedyBlocks (fun _ => 18482581011223) integerBudget primes).dropLast

/-- The final 28 primes remain in the open block, while these sixteen completed
blocks are unchanged by every prime in the rest of the physical part. -/
theorem physical_blocks : ∃ later, greedyOf 0 = blocks ++ later := by
  obtain ⟨tail,ht⟩ := suffix_exists
  unfold greedyOf
  rw [← primeList_eq,ht,show binU = binWeight from funext binU_eq_binWeight]
  obtain ⟨later,hl⟩ := closed_blocks_prefix binWeight integerBudget primes tail [] 0
  refine ⟨later, ?_⟩
  rw [greedyBlocks,hl,greedyAux_congr binWeight (fun _ => 18482581011223) _ primes [] 0 weight_eq]
  rfl

theorem closed_heads : blocks.map (fun B => B.headD 0) = [
    19951627, 19952923, 19954139, 19955359, 19956491, 19957367, 19958443, 19959431,
    19960511, 19961659, 19963231, 19964447, 19965691, 19966831, 19967947, 19969459] := by
  decide +kernel

theorem closed_sizes : blocks.map List.length = List.replicate 16 33 := by decide +kernel

end Sarkozy.PaperNumbers.HistogramReplay.FirstBin
