module

public import Supplement.SelectedOperatorReduction

/-! The nine high LL20 lower and upper prices decrease together. At a prime
above the first high anchor, the last eligible row implies all preceding
certificates, including at primes beyond the final anchor. -/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime

open Sarkozy.UpperCapsPaper

def highBand (j : Fin 9) : Fin 310 := ⟨301 + j.val, by omega⟩

def highRow (j : Fin 9) : CapRow := capRow (highBand j) .LL20

private theorem highOrder : ∀ i j : Fin 9, i ≤ j →
    (highRow i).anchor ≤ (highRow j).anchor ∧
    (highRow j).g ≤ (highRow i).g ∧ (highRow j).B ≤ (highRow i).B := by
  decide +kernel

def highEligible (p : ℕ) : Finset (Fin 9) :=
  Finset.univ.filter fun j => (highRow j).anchor ≤ (p : ℚ)

theorem firstHighAnchor : (highRow 0).anchor = 2 ^ 52 := by decide +kernel

theorem highEligible_nonempty {p : ℕ} (h : 2 ^ 52 ≤ p) : (highEligible p).Nonempty := by
  refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [firstHighAnchor]
  exact_mod_cast h

/-- Index of the last of the nine high anchors reached by the prime. -/
def activeHigh (p : ℕ) (h : 2 ^ 52 ≤ p) : Fin 9 :=
  (highEligible p).max' (highEligible_nonempty h)

/-- One LL20 physical estimate per class-three prime at and above the
first high anchor. Both signed prices are those of the selected row. -/
def HighRootPrimeEstimates : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 → ∀ (h : 2 ^ 52 ≤ p),
    CapPrime .LL20 (highRow (activeHigh p h)).g (highRow (activeHigh p h)).B p

theorem highRootAnchors_iff : RootAnchorsA ↔ HighRootPrimeEstimates := by
  constructor
  · intro h p _ hp h52
    let j := activeHigh p h52
    have he : j ∈ highEligible p := Finset.max'_mem _ _
    have ha := (Finset.mem_filter.mp he).2
    exact h (highBand j) (by simp [highBand]) p hp (by exact_mod_cast ha)
  · intro h k hk p _ hp ha
    let i : Fin 9 := ⟨k.val - 301, by omega⟩
    have hki : highBand i = k := Fin.ext (by dsimp [highBand, i]; omega)
    have hai : (highRow i).anchor ≤ (p : ℚ) := by
      rw [highRow, hki]
      exact_mod_cast ha
    have hfirst := (highOrder 0 i (Fin.zero_le _)).1.trans hai
    rw [firstHighAnchor] at hfirst
    have h52 : 2 ^ 52 ≤ p := by exact_mod_cast hfirst
    have hij : i ≤ activeHigh p h52 :=
      Finset.le_max' (highEligible p) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai⟩)
    obtain ⟨_, hg, hB⟩ := highOrder i (activeHigh p h52) hij
    have goal := (h p hp h52).mono (g' := (highRow i).g) (B' := (highRow i).B)
      (by exact_mod_cast hg) (by exact_mod_cast hB)
    simpa only [highRow, hki] using goal

end Sarkozy.RecordInduction.UpperPrime
