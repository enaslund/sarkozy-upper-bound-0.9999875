module

public import Supplement.SelectedHistogramWeights

/-! Finite integer comparison for the recorded greedy-block histogram. The
actual and recorded entries are accumulated in arrays indexed by bucket. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay

open Finset Sarkozy.PartV Sarkozy.PartVLaws

/-- Enumerate the primes congruent to 3 modulo 4 in the half-open part. -/
def primeList (k : ℕ) : List ℕ :=
  (List.range' (4*(partE k/4)+3) (partE (k+1)/4 - partE k/4) 4).filter fun p => p.Prime

theorem primeList_eq (k : ℕ) : primeList k = partList k := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
    ((List.sortedLT_range' _ _ (by decide : (4:ℕ) ≠ 0)).pairwise.sublist List.filter_sublist)
    (partList_sorted k)
  intro p
  rw [mem_partList]
  simp only [List.mem_filter, List.mem_range', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨j,hj,rfl⟩,hprime⟩
    refine ⟨hprime, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨hprime,hmod,hl,hu⟩
    refine ⟨⟨p/4 - partE k/4, ?_, ?_⟩,hprime⟩ <;> omega

def bucket (u : ℕ → ℕ) (B : List ℕ) : ℕ := (2^16 * blockU u B) ⌈/⌉ integerBudget

theorem bucket_eq (u : ℕ → ℕ) (B : List ℕ) : bucket u B = blockBin u B := by
  have h : (((2^16:ℕ):ℝ)) = (2:ℝ)^16 := by norm_num
  rw [bucket, blockBin, ← ceil_quotient, Nat.cast_mul, h]

abbrev Entry := ℕ × ℕ × ℕ

def blockEntry (u : ℕ → ℕ) (B : List ℕ) : Entry :=
  (bucket u B, weight 2 (B.headD 0), weight 3 (B.headD 0))

def entries (u : ℕ → ℕ) (k : ℕ) : List Entry :=
  (greedyBlocks u integerBudget (primeList k)).map (blockEntry u)

def entrySum (xs : List Entry) (d b : ℕ) : ℕ :=
  (xs.map fun e => if e.1 = b then wsel d e else 0).sum

private theorem actual_sum (u : ℕ → ℕ) (hu : ∀ p, binU p = u p) (k d b : ℕ) (hd : d=2 ∨ d=3) :
    entrySum (entries u k) d b =
      (((greedyOf k).filter fun B => blockBin binU B = b).map fun B => weight d (B.headD 0)).sum := by
  have he : binU = u := funext hu
  subst u
  unfold entries
  rw [primeList_eq]
  change entrySum ((greedyOf k).map _) d b = _
  induction greedyOf k with
  | nil => rfl
  | cons B Bs ih =>
    by_cases hb : blockBin binU B = b <;> rcases hd with rfl | rfl <;>
      simpa [entrySum,blockEntry,bucket_eq,hb,wsel] using ih

def bump (d : ℕ) (a : Array ℕ) (e : Entry) : Array ℕ :=
  a.modify e.1 (· + wsel d e)

private theorem fold_sum (xs : List Entry) (d b : ℕ) (a : Array ℕ) (hb : b < a.size) :
    (xs.foldl (bump d) a)[b]?.getD 0 = a[b]?.getD 0 + entrySum xs d b := by
  induction xs generalizing a with
  | nil => simp [entrySum]
  | cons e es ih =>
    rw [List.foldl_cons, ih _ (by simpa [bump] using hb)]
    simp only [entrySum,List.map_cons,List.sum_cons,bump,Array.getElem?_modify,
      getElem?_pos a b hb]
    by_cases he : e.1 = b <;> simp [he,Nat.add_assoc]

def sums (xs : List Entry) (d : ℕ) : Array ℕ :=
  xs.foldl (bump d) (Array.replicate (2^16+1) 0)

theorem sums_spec (xs : List Entry) (d b : ℕ) (hb : b ≤ 2^16) :
    (sums xs d)[b]?.getD 0 = entrySum xs d b := by
  have hb' : b < 2^16+1 := by omega
  rw [sums,fold_sum _ _ _ _ (by simpa using hb'),Array.getElem?_replicate,ite_eq_left hb']
  exact Nat.zero_add _

def compareDegree (xs ys : List Entry) (d : ℕ) : Bool :=
  let a := sums xs d
  let b := sums ys d
  (List.range' 1 (2^16)).all fun n => a[n]?.getD 0 ≤ b[n]?.getD 0

theorem compare_spec (xs ys : List Entry) (d : ℕ) :
    compareDegree xs ys d = true ↔ ∀ b ∈ Icc 1 (2^16), entrySum xs d b ≤ entrySum ys d b := by
  simp only [compareDegree, List.all_eq_true, List.mem_range'_1, decide_eq_true_eq, mem_Icc]
  constructor <;> intro h b hb
  · have he := h b ⟨hb.1,by omega⟩
    rwa [sums_spec xs d b hb.2,sums_spec ys d b hb.2] at he
  · have hb' : b ≤ 2^16 := by omega
    rw [sums_spec xs d b hb',sums_spec ys d b hb']
    exact h _ ⟨hb.1,hb'⟩

/-- The entire finite comparison with integer prime weights u. Each row
checks both degrees and all 65,536 admissible buckets. -/
def check (u : ℕ → ℕ) : Bool :=
  (List.range 35).all fun k =>
    let xs := entries u k
    let ys := histN k
    compareDegree xs ys 2 && compareDegree xs ys 3

/-- The 35 selected parts have 9,388 recorded part/bucket pairs. -/
theorem recorded_bucket_count : ((List.range 35).map fun k => (histN k).length).sum = 9388 := by
  decide +kernel

/-- Check a consecutive range of complete physical parts. -/
def checkParts (u : ℕ → ℕ) (start count : ℕ) : Bool :=
  (List.range' start count).all fun k =>
    let xs := entries u k
    let ys := histN k
    compareDegree xs ys 2 && compareDegree xs ys 3

theorem checkParts_append (u : ℕ → ℕ) (start a b : ℕ) :
    checkParts u start (a+b) = (checkParts u start a && checkParts u (start+a) b) := by
  simp only [checkParts, ← List.range'_append, Nat.one_mul, List.all_append]

theorem checkParts_all (u : ℕ → ℕ) : checkParts u 0 35 = check u := by
  simp [checkParts,check,List.range_eq_range']

theorem check_after_first_part (u : ℕ → ℕ)
    (h₂ : compareDegree (entries u 0) (histN 0) 2 = true)
    (h₃ : compareDegree (entries u 0) (histN 0) 3 = true) :
    checkParts u 1 34 = true ↔ check u = true := by
  have h : checkParts u 0 1 = true := by simp [checkParts,List.range',h₂,h₃]
  rw [← checkParts_all, show 35 = 1+34 by decide, checkParts_append, h, Bool.true_and, Nat.zero_add]

theorem check_iff (u : ℕ → ℕ) (hu : ∀ p, binU p = u p) :
    check u = true ↔ HistogramClaim := by
  rw [histogram_iff]
  simp only [check,List.all_eq_true,List.mem_range,Bool.and_eq_true,compare_spec]
  constructor
  · intro h k hk d hd b hb
    rw [← actual_sum u hu k d b hd]
    rcases hd with rfl | rfl
    · exact (h k hk).1 b hb
    · exact (h k hk).2 b hb
  · intro h k hk
    constructor
    · intro b hb
      rw [actual_sum u hu k 2 b (Or.inl rfl)]
      exact h k hk 2 (Or.inl rfl) b hb
    · intro b hb
      rw [actual_sum u hu k 3 b (Or.inr rfl)]
      exact h k hk 3 (Or.inr rfl) b hb

end Sarkozy.PaperNumbers.HistogramReplay
