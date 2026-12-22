module

public import Supplement.SelectedHistogramPrefix

/-! Subtract a verified prefix from the two recorded histogram capacities.
The first unfinished block starts at the prime that overflowed the previous block. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

def residualDegree (paid rest ledger : List Entry) (d : ℕ) : Bool :=
  let p := sums paid d
  let r := sums rest d
  let l := sums ledger d
  (List.range' 1 (2^16)).all fun b =>
    r[b]?.getD 0 ≤ l[b]?.getD 0 - p[b]?.getD 0

theorem residualDegree_iff (paid rest ledger : List Entry) (d : ℕ)
    (fits : ∀ b ∈ Icc 1 (2^16), entrySum paid d b ≤ entrySum ledger d b) :
    residualDegree paid rest ledger d = true ↔ compareDegree (paid ++ rest) ledger d = true := by
  rw [compare_spec]
  simp only [residualDegree,List.all_eq_true,List.mem_range'_1,decide_eq_true_eq]
  have hadd (b : ℕ) : entrySum (paid ++ rest) d b = entrySum paid d b + entrySum rest d b := by
    simp [entrySum]
  constructor
  · intro h b hb
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hb
    have hh := h b ⟨hlo,by omega⟩
    rw [sums_spec _ _ _ hhi,sums_spec _ _ _ hhi,sums_spec _ _ _ hhi] at hh
    rw [hadd]
    have := fits b hb
    omega
  · intro h b hb
    have hb' : b ∈ Icc 1 (2^16) := mem_Icc.mpr ⟨hb.1, by omega⟩
    have hh := h b hb'
    rw [hadd] at hh
    have hhi := (mem_Icc.mp hb').2
    rw [sums_spec _ _ _ hhi,sums_spec _ _ _ hhi,sums_spec _ _ _ hhi]
    omega

/-- The outstanding comparison on the first part and all later parts. -/
def checkAfter (u : ℕ → ℕ) (paid rest : List Entry) : Bool :=
  (residualDegree paid rest (histN 0) 2 && residualDegree paid rest (histN 0) 3) &&
    (List.range' 1 34).all fun k =>
      let xs := entries u k
      compareDegree xs (histN k) 2 && compareDegree xs (histN k) 3

theorem checkAfter_iff (u : ℕ → ℕ) (paid rest : List Entry)
    (h : entries u 0 = paid ++ rest)
    (fits : ∀ d, d = 2 ∨ d = 3 → ∀ b ∈ Icc 1 (2^16), entrySum paid d b ≤ entrySum (histN 0) d b) :
    checkAfter u paid rest = true ↔ check u = true := by
  simp only [checkAfter, check, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    List.mem_range'_1, residualDegree_iff _ _ _ 2 (fits _ (Or.inl rfl)),
    residualDegree_iff _ _ _ 3 (fits _ (Or.inr rfl)), ← h]
  constructor
  · rintro ⟨hzero,hlater⟩ k hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact hzero
    · exact hlater k ⟨hpos,by omega⟩
  · intro hfull
    exact ⟨hfull 0 (by decide),fun k hk => hfull k (by omega)⟩

namespace Prefix

def firstEntry : Entry := (63780, 1985506307687697288887, 444510590579098543)

/-- Start the next physical block with the overflow prime already in its accumulator. -/
def remainingEntries : List Entry :=
  (greedyAux binWeight integerBudget laterPrimes [19952923] (binWeight 19952923)).map (blockEntry binWeight)

theorem entries_split : entries binWeight 0 = [firstEntry] ++ remainingEntries := by
  have h₁ : blockEntry binWeight firstBlock = firstEntry := by
    have hh := entry_head
    rw [entries,primeList_split,firstBlock_closes] at hh
    exact Option.some.inj hh
  rw [entries,primeList_split,firstBlock_closes,List.map_cons,h₁]
  simp only [remainingEntries, List.cons_append, List.nil_append]

/-- Boolean whose first comparison uses the recorded capacity left after the checked block. -/
def remainingCheck : Bool := checkAfter binWeight [firstEntry] remainingEntries

theorem remainingCheck_iff : remainingCheck = true ↔ check binWeight = true := by
  apply checkAfter_iff _ _ _ entries_split
  intro d hd b _
  by_cases hb : b = 63780
  · subst b
    rcases hd with rfl | rfl <;> decide +kernel
  · simp [entrySum,firstEntry,Ne.symm hb]

end Prefix
end Sarkozy.PaperNumbers.HistogramReplay
