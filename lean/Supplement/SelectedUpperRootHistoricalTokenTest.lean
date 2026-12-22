module

public import Supplement.SelectedUpperRootHistoricalGrid

/-! A finite test for the remaining historical LL20 and LL22 forests.
The witness consists solely of lists of packed natural-number tokens, divided
at class boundaries. The physical witness checker determines the summary of
each chunk and the starting key of the next one. All price comparisons use
the leaf outputs of this same stream. -/

@[expose] public section

namespace Sarkozy.HistoricalHigh

open F3Kernel HistoricalAssembly HistoricalForest Supplement.AnchorPrice
open HistoricalFull.FourColumns
open RecordInduction.UpperPrime.RootFrame.HistoricalGrid

/-- Decode summaries from tokens, carrying the last key across chunk boundaries. -/
noncomputable def readChunks (G : Consts) (lo : ℕ) :
    List (List ℕ) → Option (List CertificateChunk)
  | [] => some []
  | ts :: rest => do
    let summary ← chunk G lo ts
    let cs ← readChunks G summary.last rest
    return ⟨ts, summary⟩ :: cs

theorem readChunks_accepted {G : Consts} {lo : ℕ} {blocks : List (List ℕ)}
    {cs : List CertificateChunk} (h : readChunks G lo blocks = some cs) :
    ChunksAccepted G lo cs := by
  induction blocks generalizing lo cs with
  | nil =>
    simp only [readChunks, Option.some.injEq] at h
    subst cs
    trivial
  | cons ts rest ih =>
    cases hs : chunk G lo ts with
    | none => simp [readChunks, hs] at h
    | some summary =>
      cases ht : readChunks G summary.last rest with
      | none => simp [readChunks, hs, ht] at h
      | some tail =>
        simp [readChunks, hs, ht] at h
        subst cs
        exact ⟨hs, ih ht⟩

theorem readChunks_of_accepted {G : Consts} {lo : ℕ} {cs : List CertificateChunk}
    (h : ChunksAccepted G lo cs) :
    readChunks G lo (cs.map CertificateChunk.tokens) = some cs := by
  induction cs generalizing lo with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨hs, ht⟩ := h
    simp [readChunks, hs, ih ht]

/-- Reject invalid tokens first. Then check the final key, exact Boolean mass,
and every integer price allowance (19 low and 5 high anchors, each with
three witness sizes and two exponent parities). -/
noncomputable def acceptsGap (c : Cut) (blocks : List (List ℕ)) : Bool :=
  let lo := headEnd c
  match readChunks (constants c) lo blocks with
  | none => false
  | some cs =>
    let os := chunksOutputs (constants c) lo cs
    decide (chunksLast lo cs ≤ startKey ∧ chunksMass cs = gapMass c ∧
      (∀ j i b, totals c os j i b ≤ lowRoom c j i b) ∧
      (∀ j i b, charge c j i b os ≤ highRoom c j i b))

/-- The existential budget in the all-band theorem is exactly the existence
of raw tokens passing the finite test. No endpoint, summary, mass, or price
table needs to be supplied by the caller. -/
theorem paid_iff_tokens (c : RecordInduction.UpperPrime.RootFrame.Cut) :
    Paid c ↔ ∃ blocks, acceptsGap (histCut c) blocks = true := by
  constructor
  · rintro ⟨mid, low, high, ⟨cs, v, hv⟩, ordered, hl, hh⟩
    refine ⟨cs.map CertificateChunk.tokens, ?_⟩
    simp only [acceptsGap, readChunks_of_accepted v.accepted]
    apply decide_eq_true
    exact ⟨v.last.trans_le ordered, v.mass_eq, by rwa [v.prices], fun j i b =>
      (hv j i b).trans_le (hh j i b)⟩
  · rintro ⟨blocks, h⟩
    unfold acceptsGap at h
    cases hc : readChunks (constants (histCut c)) (headEnd (histCut c)) blocks with
    | none => simp [hc] at h
    | some cs =>
      simp only [hc, decide_eq_true_eq] at h
      obtain ⟨ordered, hm, hl, hh⟩ := h
      exact ⟨_, _, _, ⟨cs, ⟨readChunks_accepted hc, rfl, hm, rfl⟩, fun _ _ _ => rfl⟩,
        ordered, hl, hh⟩

end Sarkozy.HistoricalHigh
