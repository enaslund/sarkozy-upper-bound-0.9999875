module

public import Supplement.SelectedHistogramPrefix

/-! Packed primality certificates on the progression of residue-three labels. A
bit represents one candidate. Each bit is checked against a gcd with the common
factorial before its decoded prime list is used. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.Masks

open Prefix

/-- A row consists of a candidate count and its bit mask, in increasing prime-label order. -/
abbrev Row := ℕ × ℕ

def labels (start : ℕ) (row : Row) : List ℕ :=
  (List.range' start row.1 4).filter fun p => row.2.testBit ((p-start)/4)

def checkRow (start factor : ℕ) (row : Row) : Bool :=
  (List.range row.1).all fun i => row.2.testBit i == decide ((start+4*i).Coprime factor)

theorem labels_eq (start factor : ℕ) (row : Row) (h : checkRow start factor row = true) :
    labels start row = ((List.range' start row.1 4).filter fun p => p.Coprime factor) := by
  apply List.filter_congr
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hp
  rw [show (start + 4*i - start)/4 = i by omega]
  exact beq_iff_eq.mp ((List.all_eq_true.mp h) i (List.mem_range.mpr hi))

def span (rows : List Row) : ℕ := (rows.map Prod.fst).sum

def decode (start : ℕ) : List Row → List ℕ
  | [] => []
  | row :: rows => labels start row ++ decode (start+4*row.1) rows

def check (start factor : ℕ) : List Row → Bool
  | [] => true
  | row :: rows => checkRow start factor row && check (start+4*row.1) factor rows

theorem decode_coprime (start factor : ℕ) (rows : List Row) (h : check start factor rows = true) :
    decode start rows = ((List.range' start (span rows) 4).filter fun p => p.Coprime factor) := by
  induction rows generalizing start with
  | nil => simp [decode,span]
  | cons row rows ih =>
    obtain ⟨hr,ht⟩ := Bool.and_eq_true_iff.mp h
    rw [decode,labels_eq start factor row hr,ih _ ht, ← List.filter_append,List.range'_append]
    rfl

/-- For a segment covered by the small divisors, a checked mask recovers exactly
the original primality filter. -/
theorem decode_primes (start m : ℕ) (rows : List Row) (hs : 2 ≤ start) (hl : m < start)
    (hh : (start+4*span rows).sqrt ≤ m) (h : check start (Nat.factorialBinarySplitting m) rows) :
    decode start rows = ((List.range' start (span rows) 4).filter fun p => p.Prime) := by
  rw [decode_coprime _ _ _ h,filter_range_eq _ _ _ m hs hl hh]

open Sarkozy.PartV

private theorem greedyAux_nonempty (u : ℕ → ℕ) (U : ℕ) (xs cur : List ℕ) (s : ℕ) :
    greedyAux u U xs cur s ≠ [] := by
  induction xs generalizing cur s with
  | nil => simp [greedyAux]
  | cons p xs ih => unfold greedyAux; split <;> simp_all

/-- The final block of a prefix may continue into the tail. Every preceding
block is already final, independently of the contents of the tail. -/
theorem closed_blocks_prefix (u : ℕ → ℕ) (U : ℕ) (xs tail cur : List ℕ) (s : ℕ) :
    ∃ later, greedyAux u U (xs ++ tail) cur s =
      (greedyAux u U xs cur s).dropLast ++ later := by
  induction xs generalizing cur s with
  | nil => exact ⟨_, rfl⟩
  | cons p ps ih =>
    by_cases hf : s + u p ≤ U
    · simpa only [List.cons_append,greedyAux,ite_eq_left hf] using ih (p :: cur) (s + u p)
    · obtain ⟨later,hl⟩ := ih [p] (u p)
      refine ⟨later, ?_⟩
      simp only [List.cons_append,greedyAux,ite_eq_right hf,
        List.dropLast_cons_of_ne_nil (greedyAux_nonempty u U ps [p] (u p)),hl]

theorem greedyAux_congr (u v : ℕ → ℕ) (U : ℕ) (xs cur : List ℕ) (s : ℕ)
    (h : ∀ p ∈ xs, u p = v p) : greedyAux u U xs cur s = greedyAux v U xs cur s := by
  induction xs generalizing cur s with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p List.mem_cons_self
    have ht : ∀ q ∈ ps, u q = v q := fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [greedyAux,hp]
    split <;> rw [ih _ _ ht]

end Sarkozy.PaperNumbers.HistogramReplay.Masks
