module

public import Supplement.SelectedHistogramReplay
public import Mathlib.Data.Nat.Prime.Factorial

/-! A full greedy block of the first physical prime part. The kernel checks every
candidate up to and including the prime that forces the first block to close. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.Prefix

open Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

/-- A single factorial tests all potential small factors of every prime candidate
in a short segment. Binary splitting evaluates the same factorial at logarithmic depth. -/
theorem prime_iff_coprime {p m : ℕ} (hp : 2 ≤ p) (hlo : p.sqrt ≤ m) (hhi : m < p) :
    p.Prime ↔ p.Coprime (Nat.factorialBinarySplitting m) := by
  rw [← Nat.factorial_eq_factorialBinarySplitting]
  refine ⟨fun h => h.coprime_factorial_of_lt hhi, fun h => ?_⟩
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hp, fun d hd hds hdp => ?_⟩
  have hdiv := Nat.dvd_gcd hdp (Nat.dvd_factorial (by omega) (hds.trans hlo))
  rw [show p.gcd m.factorial = 1 from h] at hdiv
  have := Nat.eq_one_of_dvd_one hdiv
  omega

/-- Exact primality filtering on an arithmetic progression, with one common factorial. -/
theorem filter_range_eq (start n step m : ℕ) (hstart : 2 ≤ start) (hl : m < start)
    (hh : (start+step*n).sqrt ≤ m) :
    ((List.range' start n step).filter fun q => q.Prime) =
      ((List.range' start n step).filter fun q => q.Coprime (Nat.factorialBinarySplitting m)) := by
  apply List.filter_congr
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hp
  have hlt := Nat.mul_le_mul_left step hi.le
  exact decide_eq_decide.mpr (prime_iff_coprime (by omega) ((Nat.sqrt_le_sqrt (by omega)).trans hh) (by omega))

def firstBlock : List ℕ := [
  19951627, 19951747, 19951759, 19951823, 19951831, 19951859, 19951891, 19952011,
  19952047, 19952099, 19952159, 19952171, 19952267, 19952279, 19952311, 19952351,
  19952411, 19952419, 19952423, 19952447, 19952459, 19952467, 19952503, 19952507,
  19952519, 19952531, 19952567, 19952591, 19952663, 19952719, 19952771, 19952791,
  19952887]

/-- These are precisely the primes in the first 335 residue-three positions. -/
theorem primes_first_335 :
    ((List.range' 19951587 335 4).filter fun q => q.Prime) = firstBlock ++ [19952923] := by
  rw [filter_range_eq _ _ _ 4800 (by decide) (by decide) (by decide +kernel)]
  decide +kernel

def laterPrimes : List ℕ :=
  (List.range' (19951587+4*335) 451108 4).filter fun p => p.Prime

theorem primeList_split : primeList 0 = firstBlock ++ 19952923 :: laterPrimes := by
  have h : partE 1 / 4 - partE 0 / 4 = 335 + 451108 := by decide +kernel
  have hbase : 4 * (partE 0 / 4) + 3 = 19951587 := by decide +kernel
  unfold primeList
  rw [show 0+1 = 1 by rfl, h, hbase, ← List.range'_append, List.filter_append, primes_first_335]
  simp [laterPrimes]

theorem primeList_zero : ∃ later, primeList 0 = firstBlock ++ 19952923 :: later :=
  ⟨laterPrimes, primeList_split⟩

/-- A prefix whose total fits is consumed without closing a block. -/
theorem consume_prefix (u : ℕ → ℕ) (U : ℕ) (xs tail cur : List ℕ) (s : ℕ)
    (h : s + blockU u xs ≤ U) :
    greedyAux u U (xs ++ tail) cur s =
      greedyAux u U tail (xs.reverse ++ cur) (s + blockU u xs) := by
  induction xs generalizing s cur with
  | nil => simp [blockU]
  | cons p ps ih =>
    simp only [blockU,List.map_cons,List.sum_cons] at h
    have hfit : s + u p ≤ U := by omega
    simp only [List.cons_append,greedyAux,ite_eq_left hfit]
    rw [ih _ _ (by simpa [blockU,Nat.add_assoc] using h)]
    simp [blockU,Nat.add_assoc]

/-- The following prime witnesses the boundary even when the remaining list is unknown. -/
theorem closes_prefix (u : ℕ → ℕ) (U : ℕ) (xs tail : List ℕ) (p : ℕ)
    (hfit : blockU u xs ≤ U) (hspill : U < blockU u xs + u p) :
    greedyBlocks u U (xs ++ p :: tail) = xs :: greedyAux u U tail [p] (u p) := by
  unfold greedyBlocks
  rw [consume_prefix u U xs _ [] 0 (by simpa using hfit)]
  simp [greedyAux, Nat.not_le.mpr hspill]

private theorem first_weight {p : ℕ} (hl : 19951587 ≤ p) (hh : p ≤ 19952923) :
    binWeight p = 18482581011223 := by
  have hlow : binE 174 = 19951402 := by decide +kernel
  have hhigh : binE (174+1) = 19971354 := by decide +kernel
  unfold binWeight
  rw [upperIndex_of_interval (i := 174) (by unfold XCh; omega) (by decide)
    (by omega) (by omega)]
  decide +kernel

theorem firstBlock_sum : blockU binWeight firstBlock = 609925173370359 := by
  have hh : firstBlock.all (fun p => decide (19951587 ≤ p ∧ p ≤ 19952923)) = true := by decide +kernel
  have hm : firstBlock.map binWeight = firstBlock.map (fun _ => 18482581011223) :=
    List.map_congr_left fun p hp => by
      obtain ⟨hl,hu⟩ := of_decide_eq_true ((List.all_eq_true.mp hh) p hp)
      exact first_weight hl hu
  unfold blockU
  rw [hm]
  decide +kernel

theorem firstBlock_closes (later : List ℕ) :
    greedyBlocks binWeight integerBudget (firstBlock ++ 19952923 :: later) =
      firstBlock :: greedyAux binWeight integerBudget later [19952923] (binWeight 19952923) := by
  apply closes_prefix
  · rw [firstBlock_sum]
    decide
  · rw [firstBlock_sum,first_weight (p := 19952923) (by decide) (by decide)]
    decide

/-- The head of the original noncomputable physical greedy partition. -/
theorem physical_head : (greedyOf 0).head? = some firstBlock := by
  obtain ⟨later,hl⟩ := primeList_zero
  unfold greedyOf
  rw [← primeList_eq, hl, show binU = binWeight from funext binU_eq_binWeight, firstBlock_closes]
  rfl

/-- The bucket and both integer histogram weights of the physical block. -/
theorem entry_head : (entries binWeight 0).head? =
    some (63780, 1985506307687697288887, 444510590579098543) := by
  obtain ⟨later,hl⟩ := primeList_zero
  unfold entries
  rw [hl,firstBlock_closes]
  simp only [List.map_cons,List.head?_cons,blockEntry,bucket,firstBlock_sum]
  decide +kernel

end Sarkozy.PaperNumbers.HistogramReplay.Prefix
