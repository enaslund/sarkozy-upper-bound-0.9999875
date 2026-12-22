module

public import Supplement.LowBandSound
public import Supplement.LowBandCheck0
public import Supplement.LowBandCheck75
public import Supplement.LowBandCheck150
public import Supplement.LowBandCheck225
public import Supplement.PublishedPhysicalBound

/-! The published-exponent log-cell enclosures for all 301 two-cell bands. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.ChargeIntervals

open Sarkozy.NumericalFields Sarkozy.UpperComparison

theorem near_enclosures (k : Fin 310) (hk : k.val < 301) (d : ℕ) (hd : d ∈ upperDegrees) :
    ∑ j ∈ range (bandN k), UpperPrice.chordCell decay d k j ≤ (UpperPrice.chargeQ k d : ℝ) := by
  have h := Fixed.joinRange (Fixed.joinRange Fixed.low_0_75 Fixed.low_75_150)
    (Fixed.joinRange Fixed.low_150_225 Fixed.low_225_301)
  exact Fixed.band_sound hk (h k (Nat.zero_le _) hk) hd

/-- These nine bands use the long runs of constant cell cardinality. -/
def FarEnclosures : Prop :=
  ∀ k : Fin 310, 301 ≤ k.val → ∀ d ∈ upperDegrees,
    ∑ j ∈ range (bandN k), UpperPrice.chordCell decay d k j ≤ (UpperPrice.chargeQ k d : ℝ)

theorem all_enclosures (far : FarEnclosures) : Selected.CellEnclosures := by
  intro k d hd
  by_cases hk : k.val < 301
  · exact near_enclosures k hk d hd
  · exact far k (by omega) d hd

end Sarkozy.RecordInduction.ChargeIntervals
