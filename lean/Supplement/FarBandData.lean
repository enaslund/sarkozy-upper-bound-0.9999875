module

public import Supplement.UpperChargeCells
public import Sarkozy.HsumProof.BandUB

/-! The recorded dyadic far bands and their constant-cardinality runs. Run
endpoints are inclusive, while the replay passes a starting index and a length. -/

@[expose] public section

namespace Sarkozy.RecordInduction.ChargeIntervals.Fixed

open Sarkozy.PartV Sarkozy.PaperNumbers Sarkozy.NumericalFields Sarkozy.HsumProof

theorem far_count (k : Fin 310) (hk : 301 ≤ k.val) :
    bandN k = 128 * (farB' k - farB k) := bandN_far k hk

theorem far_card (k : Fin 310) (hk : 301 ≤ k.val) (j : ℕ) :
    bnc k j = runCard (farRuns k) j := by
  simp only [bnc, rule_far k hk, farRule, farRuns]

theorem far_log (k : Fin 310) (hk : 301 ≤ k.val) (j : ℕ) :
    Real.log (bx k j) = ((farB k : ℝ) + (j : ℝ) / 128) * Real.log 2 := by
  have hkf : k = ⟨301 + (farIdx k).val, by omega⟩ := by
    apply Fin.ext
    simp only [farIdx]
    omega
  have h := farBand_spec (farIdx k)
  rw [← hkf] at h
  have hxy : bandOf k = (2 ^ farB k, 2 ^ farB' k) := h.1
  have hx : ((bandOf k).1 : ℝ) = (2 : ℝ) ^ farB k := by rw [hxy]; push_cast; rfl
  have hy : ((bandOf k).2 : ℝ) = (2 : ℝ) ^ farB' k := by rw [hxy]; push_cast; rfl
  unfold bx
  rw [hx, hy, far_count k hk]
  exact log_cellPoint_pow2 h.2 j

theorem far_step (k : Fin 310) (hk : 301 ≤ k.val) (j : ℕ) :
    Real.log (bx k (j+1)) - Real.log (bx k j) = Real.log 2 / 128 := by
  rw [far_log k hk, far_log k hk]
  push_cast
  ring

theorem far_width (k : Fin 310) (hk : 301 ≤ k.val) :
    (Real.log (bandOf k).2 - Real.log (bandOf k).1) / bandN k = Real.log 2 / 128 :=
  (UpperPrice.log_bx_step k 0).symm.trans (far_step k hk 0)

private def RunsOK (lo hi : ℕ) (rows : List (ℕ × ℕ × ℕ)) : Prop :=
  covers 0 rows (128 * (hi-lo)) = true ∧
  (∀ r ∈ rows, r.1 ≤ r.2.1 ∧ r.2.1 < 128*(hi-lo)) ∧
  ∀ r ∈ rows, ∀ s ∈ rows, r = s ∨ r.2.1 < s.1 ∨ s.2.1 < r.1

private instance (lo hi : ℕ) (rows : List (ℕ × ℕ × ℕ)) : Decidable (RunsOK lo hi rows) := by
  unfold RunsOK
  infer_instance

private theorem runs_verified : ∀ f : Fin 9,
    RunsOK (farBand f).1 (farBand f).2.1 (farBand f).2.2 := by decide +kernel

/-- Every cell index lies in exactly one of the published runs. -/
theorem far_unique_run {k : Fin 310} (hk : 301 ≤ k.val) {j : ℕ} (hj : j < bandN k) :
    ∃! r : ℕ × ℕ × ℕ, r ∈ farRuns k ∧ r.1 ≤ j ∧ j ≤ r.2.1 := by
  have h : RunsOK (farB k) (farB' k) (farRuns k) := runs_verified (farIdx k)
  rw [far_count k hk] at hj
  obtain ⟨r, hr, h₁, h₂⟩ := covers_spec _ _ _ h.1 j (Nat.zero_le _) hj
  refine ⟨r, ⟨hr,h₁,h₂⟩, ?_⟩
  rintro s ⟨hs,h₃,h₄⟩
  rcases h.2.2 s hs r hr with heq | hlt | hlt
  · exact heq
  · omega
  · omega

/-- Read the physical cardinality directly from a containing run. -/
theorem far_card_of_run {k : Fin 310} (hk : 301 ≤ k.val) {j : ℕ} {r : ℕ × ℕ × ℕ}
    (hr : r ∈ farRuns k) (hj₁ : r.1 ≤ j) (hj₂ : j ≤ r.2.1) : bnc k j = r.2.2 := by
  have h : RunsOK (farB k) (farB' k) (farRuns k) := runs_verified (farIdx k)
  have hj : j < bandN k := by rw [far_count k hk]; exact hj₂.trans_lt (h.2.1 r hr).2
  rw [far_card k hk, runCard]
  cases hf : (farRuns k).find? (fun s => decide (s.1 ≤ j ∧ j ≤ s.2.1)) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact False.elim (hf r hr (decide_eq_true ⟨hj₁,hj₂⟩))
  | some s =>
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    have heq := (far_unique_run hk hj).unique
      ⟨List.mem_of_find?_eq_some hf,hp⟩ ⟨hr,hj₁,hj₂⟩
    rw [heq]
    rfl

/-- A single row must contain the whole block, including its last cell. -/
def farChunkOK (k : Fin 310) (start len n : ℕ) : Bool :=
  (farRuns k).any fun r => decide (r.1 ≤ start ∧ start + len ≤ r.2.1 + 1 ∧ r.2.2 = n)

theorem farChunk_card {k : Fin 310} {start len n i : ℕ} (hk : 301 ≤ k.val)
    (hc : farChunkOK k start len n = true) (hi : i < len) : bnc k (start+i) = n := by
  obtain ⟨r,hr,h₁,h₂,hn⟩ := (by simpa [farChunkOK, List.any_eq_true] using hc :
    ∃ r ∈ farRuns k, r.1 ≤ start ∧ start + len ≤ r.2.1 + 1 ∧ r.2.2 = n)
  exact (far_card_of_run hk hr (by omega) (by omega)).trans hn

end Sarkozy.RecordInduction.ChargeIntervals.Fixed
