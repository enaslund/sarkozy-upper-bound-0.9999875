module

public import Supplement.FarBandFastPrices
public import Supplement.FarBandLayout
public import Supplement.FarBandSound

/-! Join the bounds for consecutive pieces without inserting a restart or
losing a boundary jump where the verifier has subdivided a run. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.ChargeIntervals.Fixed

open Sarkozy.PaperNumbers Sarkozy.HsumProof Sarkozy.NumericalFields Sarkozy.UpperComparison

theorem sum_pieces {k : Fin 310} (hk : 301 ≤ k.val) {d : ℕ} (hd : d ∈ upperDegrees)
    (start : ℕ) (ps : List FarPiece) (ha : aligned k start ps = true)
    (hc : ∀ p ∈ ps, BoundedPiece (farB k) p) :
    ∑ i ∈ range (cells ps), UpperPrice.chordCell decay d k (start+i) ≤
      (ceilingSum d ps : ℝ) / farUnits := by
  obtain ⟨hd₃, hd₇⟩ := mem_Icc.mp hd
  induction ps generalizing start with
  | nil => simp [cells, ceilingSum]
  | cons p ps ih =>
    obtain ⟨⟨⟨hs,hr⟩,hp⟩,ha'⟩ := (by simpa only [aligned, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] using ha :
      ((p.start = start ∧ farChunkOK k start p.len p.card = true) ∧
       (start = 0 ∨ runCard (farRuns k) (start-1) = p.previous)) ∧ _)
    have hpc := hc p (List.mem_cons_self ..)
    have hcs : ∀ q ∈ ps, BoundedPiece (farB k) q :=
      fun q hq => hc q (List.mem_cons_of_mem _ hq)
    have hprev (h : start ≠ 0) : bnc k (start-1) = p.previous :=
      (far_card k hk _).trans (hp.resolve_left h)
    have hpart := hpc d hd (∑ i ∈ range p.len, UpperPrice.chordCell decay d k (start+i))
    rw [hs] at hpart
    have hblock := hpart (farBlock_fits hk (show 2 ≤ d by omega)
      (fun i hi => farChunk_card hk hr hi) hprev)
    rw [cells, sum_range_add, ceilingSum, Nat.cast_add, add_div]
    apply add_le_add _ _
    · exact hblock
    · simpa only [Nat.add_assoc] using ih (start+p.len) ha' hcs

theorem far_band_enclosure {k : Fin 310} (hk : 301 ≤ k.val) (ps : List FarPiece)
    (ha : farLayoutOK k ps = true) (hc : ∀ p ∈ ps, BoundedPiece (farB k) p)
    {d : ℕ} (hd : d ∈ upperDegrees) :
    ∑ j ∈ range (bandN k), UpperPrice.chordCell decay d k j ≤ (UpperPrice.chargeQ k d : ℝ) := by
  obtain ⟨⟨hal,hcells⟩,hcap⟩ := Bool.and_eq_true_iff.mp ha
    |> fun h => And.intro (Bool.and_eq_true_iff.mp h.1) h.2
  obtain ⟨hd₃,hd₇⟩ := mem_Icc.mp hd
  have hbound := List.all_eq_true.mp hcap (d-3) (List.mem_range.mpr (by omega))
  rw [show d-3+3 = d by omega] at hbound
  have h := sum_pieces hk hd 0 ps hal hc
  rw [(of_decide_eq_true hcells).trans (far_count k hk).symm] at h
  simp only [Nat.zero_add] at h
  have hq := Rat.cast_le (K := ℝ) |>.mpr (of_decide_eq_true hbound)
  exact h.trans (by simpa only [Rat.cast_div, Rat.cast_natCast] using hq)

end Sarkozy.RecordInduction.ChargeIntervals.Fixed
