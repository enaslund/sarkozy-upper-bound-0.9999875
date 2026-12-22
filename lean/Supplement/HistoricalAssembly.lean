module

public import Supplement.HistoricalFull
public import Supplement.PartitionDataReplay

/-! # Combining separately checked historical certificate chunks

A chunk can be generated and checked on its own with initial key bound zero.
An assembly may reuse its acceptance and its exact price rows if its first key
is at least the preceding chunk's final bound. Concatenation adds the checked
masses and price rows, so a later comparison never has to unfold earlier leaves.
-/

@[expose] public section

namespace Sarkozy.HistoricalAssembly

open Finset Extraction F3Kernel UpperCapsPaper HistoricalForest
open Supplement.AnchorPrice Supplement.PartitionData

abbrev Table := Fin 19 → Fin 3 → Bool → ℕ

def rowTable (rows : List (List ℕ)) : Table := fun j i odd =>
  (rows.getD j []).getD (2*i.val + odd.toNat) 0

noncomputable def totals (cut : Cut) (os : List LeafOutput) : Table := fun j i odd =>
  weightSum os (i.val+2) (if odd then oddAt cut j else evenAt cut j)

def add (a b : Table) : Table := fun j i odd => a j i odd + b j i odd

/-- All assertions on a block refer to the same token list and initial state. -/
structure Verified (cut : Cut) (lo hi mass : ℕ) (cs : List CertificateChunk)
    (table : Table) : Prop where
  accepted : ChunksAccepted (constants cut) lo cs
  last : chunksLast lo cs = hi
  mass_eq : chunksMass cs = mass
  prices : totals cut (chunksOutputs (constants cut) lo cs) = table

private theorem first_step (G : Consts) (lo t : ℕ) (ht : Nat.land t 3 = 0)
    (hle : lo ≤ Nat.shiftRight t 2) :
    step G (startState lo) t = step G (startState 0) t := by
  have h₁ := Nat.ble_eq.mpr hle
  have h₀ := Nat.ble_eq.mpr (Nat.zero_le (Nat.shiftRight t 2))
  simp only [step, ht, startState, show Nat.beq 0 1 = false from rfl,
    show Nat.beq 0 2 = false from rfl, Nat.beq_refl, Bool.cond_false, Bool.cond_true, h₁, h₀]

/-- Rebase an independent chunk without repeating any split or leaf computation. -/
theorem rebase {G : Consts} {lo : ℕ} {tokens : List ℕ} {t : ℕ}
    (head : tokens.head? = some t) (ht : Nat.land t 3 = 0) (hle : lo ≤ Nat.shiftRight t 2) :
    chunk G lo tokens = chunk G 0 tokens ∧
    leafOutputs G tokens (startState lo) = leafOutputs G tokens (startState 0) := by
  cases tokens with
  | nil => cases head
  | cons t' ts =>
    have he := Option.some.inj head
    subst t'
    have hstep := first_step G lo t ht hle
    have hr : run G (t::ts) (startState lo) = run G (t::ts) (startState 0) := by
      rw [run_cons, run_cons, hstep]
    refine ⟨?_, ?_⟩
    · unfold chunk
      unfold startState at hr
      rw [hr]
    · simp only [leafOutputs, hstep, readLeafOutput, ht, show ¬ (0 : ℕ) = 2 from by decide, ite_false]

private theorem output_append (G : Consts) (lo : ℕ) (as bs : List CertificateChunk) :
    chunksOutputs G lo (as ++ bs) =
      chunksOutputs G lo as ++ chunksOutputs G (chunksLast lo as) bs := by
  induction as generalizing lo with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append, chunksOutputs, chunksLast, ih, List.append_assoc]

theorem Verified.append {cut : Cut} {lo mid hi m n : ℕ} {as bs : List CertificateChunk} {a b : Table}
    (ha : Verified cut lo mid m as a) (hb : Verified cut mid hi n bs b) :
    Verified cut lo hi (m+n) (as ++ bs) (add a b) where
  accepted := chunksAccepted_append ha.accepted (ha.last ▸ hb.accepted)
  last := by rw [chunksLast_append, ha.last, hb.last]
  mass_eq := by rw [chunksMass_append, ha.mass_eq, hb.mass_eq]
  prices := by
    rw [output_append, ha.last, ← ha.prices, ← hb.prices]
    funext j i odd
    simp only [totals, add, weightSum, List.map_append, List.sum_append]

/-- The integer equality issued by the portable emitter yields all 114 bins of
this block. Reading an anchor uses its checked position in the factor file. -/
private theorem single_prices (cut : Cut) {tokens : List ℕ} {rows : List (List ℕ)}
    (h : (factors cut).map (fun a => replayWeights (constants cut) a tokens) = rows) :
    totals cut (leafOutputs (constants cut) tokens (startState 0)) = rowTable rows := by
  funext j i odd
  have hj : j.val < (factors cut).length := by rw [(anchors_match cut).1]; exact j.isLt
  have row : replayWeights (constants cut) (basisAt cut j) tokens = rows.getD j [] := by
    subst rows
    simp only [basisAt, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by simpa using hj :
      j.val < ((factors cut).map _).length), List.getElem_map]
  unfold rowTable
  rw [← row]
  fin_cases i <;> cases odd <;>
    simp [totals, evenAt, oddAt, replayWeights, paritySum, replayProfiles, weightSum, Function.comp_def]

theorem singleton (cut : Cut) {lo : ℕ} {t : ℕ} {tokens : List ℕ} {s : Summary}
    {rows : List (List ℕ)} (head : tokens.head? = some t) (ht : Nat.land t 3 = 0)
    (hle : lo ≤ Nat.shiftRight t 2) (hr : chunk (constants cut) 0 tokens = some s)
    (hw : (factors cut).map (fun a => replayWeights (constants cut) a tokens) = rows) :
    Verified cut lo s.last s.mass [⟨tokens,s⟩] (rowTable rows) := by
  obtain ⟨hr', hw'⟩ := rebase (G := constants cut) head ht hle
  refine ⟨⟨hr'.trans hr, trivial⟩, rfl, by simp [chunksMass], ?_⟩
  simpa only [chunksOutputs, List.append_nil, hw'] using single_prices cut hw

/-- Finite comparisons on the assembled price rows give precisely the hypotheses
of the full physical norm theorem. -/
theorem Verified.within {cut : Cut} {lo hi mass : ℕ} {cs : List CertificateChunk} {a : Table}
    (v : Verified cut lo hi mass cs a)
    (bounds : ∀ j i, a j i false ≤ (entry cut j (i.val+2)).evenSum ∧
      a j i true ≤ (entry cut j (i.val+2)).oddSum) :
    TotalsWithin cut (chunksOutputs (constants cut) lo cs) := by
  intro j k hk
  obtain ⟨i, rfl⟩ : ∃ i : Fin 3, i.val+2 = k := by
    rcases (show k = 2 ∨ k = 3 ∨ k = 4 by simpa only [mem_insert, mem_singleton] using hk) with
      rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have he := congrFun (congrFun (congrFun v.prices j) i) false
  have ho := congrFun (congrFun (congrFun v.prices j) i) true
  exact ⟨he.trans_le (bounds j i).1, ho.trans_le (bounds j i).2⟩

end Sarkozy.HistoricalAssembly
