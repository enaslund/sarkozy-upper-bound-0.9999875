module

public import Supplement.SelectedMiddleOperators

/-! The merge and constant observations of EL22 inherit the upper quadratic
form bound of the full EL22 operator at each of the two selected anchors.
Only their sharper lower bounds need separate estimates. The five nonroot
chamber cuts use one active anchor row at each prime. -/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime

open Sarkozy.PartV Sarkozy.FiveType Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs
  Sarkozy.Labellings Sarkozy.Cuts

/-- The lower quadratic form on the pullback of the observed labels. -/
def ObservedLower {O : Type} [Fintype O] [DecidableEq O]
    (obs : O → (upFieldLayer .E .L).cut.Half) (g : ℝ) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (hne : (injLabellings (ZMod p) (fieldGraph .E .L (Fin 2))).Nonempty)
    (f : (O → ZMod p) → ℝ),
    -(g * (√(p : ℝ))⁻¹) * Recentering.nrm ((upFieldLayer .E .L).halfLaw hne)
        (f ∘ fun x => x ∘ obs) ^ 2 ≤
      (upFieldLayer .E .L).cutForm hne (f ∘ fun x => x ∘ obs) (f ∘ fun x => x ∘ obs)

theorem observedCap_of_fullUpper {O : Type} [Fintype O] [DecidableEq O]
    (obs : O → (upFieldLayer .E .L).cut.Half) {p : ℕ} [Fact p.Prime] {g gFull B : ℝ}
    (full : UpLayerCutCap .E .L gFull B p) (lower : ObservedLower obs g p) :
    ObsCutCap .E .L obs g B p := by
  intro hne f
  exact ⟨lower hne f, (Spectral.cutForm_bounds_of_op (upFieldLayer .E .L) hne
    (fun v => (full hne v).1) (fun v => (full hne v).2) (f ∘ fun x => x ∘ obs)).2⟩

/-- The four full layer estimates and the lower forms on the two observations. -/
def CommonPrimeEstimate (p : ℕ) [Fact p.Prime] (high : Bool) : CommonCut → Prop
  | .obsG => ObservedLower obsRL (commonParams high .obsG).g p
  | .obsC => ObservedLower obsCL (commonParams high .obsC).g p
  | c => CommonPrime p (commonParams high c) c

/-- The two positive envelopes are exactly the recorded EL22 envelope.
This holds separately on both sides of the threshold `2^48`. -/
theorem commonPrime_iff (p : ℕ) [Fact p.Prime] (high : Bool) :
    (∀ c, CommonPrime p (commonParams high c) c) ↔ (∀ c, CommonPrimeEstimate p high c) := by
  constructor
  · intro h c
    cases c with
    | fl => exact h .fl
    | ff => exact h .ff
    | el => exact h .el
    | fe => exact h .fe
    | obsG => exact fun hne f => (h .obsG hne f).1
    | obsC => exact fun hne f => (h .obsC hne f).1
  · intro h c
    cases c with
    | fl => exact h .fl
    | ff => exact h .ff
    | el => exact h .el
    | fe => exact h .fe
    | obsG => exact observedCap_of_fullUpper obsRL (h .el) (h .obsG)
    | obsC => exact observedCap_of_fullUpper obsCL (h .el) (h .obsC)

/-- The common-cut field of the selected upper-band inputs from four full
operators and the two observed lower bounds throughout the physical prime range. -/
theorem commonPrimeInputs_of_observedLower
    (h : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 → P3 ≤ p → p < P4 →
      ∀ c, CommonPrimeEstimate p (decide (2^48 ≤ p)) c) :
    ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 → P3 ≤ p → p < P4 →
      ∀ c, CommonPrime p (commonParams (decide (2^48 ≤ p)) c) c :=
  fun p _ hp hlo hhi => (commonPrime_iff p _).mpr (h p hp hlo hhi)

open Sarkozy.BlockRows Sarkozy.BlockAdapter Sarkozy.UpperCapsPaper

/-! The nonroot chamber prices decrease at the second anchor. -/

private theorem nonrootPriceOrder (c : Cap) :
    (nonroot47 c).anchor ≤ (nonroot48 c).anchor ∧
    (nonroot48 c).g ≤ (nonroot47 c).g ∧ (nonroot48 c).B ≤ (nonroot47 c).B := by
  cases c <;> decide +kernel

/-- Each of the five nonroot chamber cuts is tested with its active row at a prime.
The rows switch at the published second anchor, `2^48`. -/
def NonrootPrimeEstimates : Prop :=
  ∀ (c : Cap), c ≠ .LL20 → ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 →
    ((nonroot47 c).anchor : ℝ) ≤ p →
    if ((nonroot48 c).anchor : ℝ) ≤ p then CapPrime c (nonroot48 c).g (nonroot48 c).B p
    else CapPrime c (nonroot47 c).g (nonroot47 c).B p

theorem nonrootAnchors_iff : NonrootAnchors ↔ NonrootPrimeEstimates := by
  constructor
  · intro h c hc p _ hp hlo
    split_ifs with hhi
    · exact (h c hc).2 p hp hhi
    · exact (h c hc).1 p hp hlo
  · intro h c hc
    obtain ⟨ha, hg, hB⟩ := nonrootPriceOrder c
    constructor
    · intro p _ hp hlo
      have hsel := h c hc p hp hlo
      split_ifs at hsel with hhi
      · exact hsel.mono (by exact_mod_cast hg) (by exact_mod_cast hB)
      · exact hsel
    · intro p _ hp hhi
      have ha' : ((nonroot47 c).anchor : ℝ) ≤ (nonroot48 c).anchor := by exact_mod_cast ha
      have hlo := ha'.trans hhi
      simpa only [ite_eq_left hhi] using h c hc p hp hlo

/-- Prime estimates for the selected upper bands, with the observed positive
quadratic forms supplied by the full EL22 operator and the nonroot chamber
cuts tested only at the active prices. -/
structure ReducedBandPrimeInputs : Prop where
  rows : ∀ k, UpperRowCert k
  lowRoot : ∀ (k : Fin 310), k.val < 301 → ∀ (p : ℕ) [Fact p.Prime],
    p % 4 = 3 → (bandOf k).1 ≤ p → p < (bandOf k).2 →
      ChamberCutCap .L (ZMod 2) (params k .root).g (params k .root).B p
  layer : ∀ (k : Fin 310) (p : ℕ) [Fact p.Prime],
    p % 4 = 3 → (bandOf k).1 ≤ p → p < (bandOf k).2 →
      UpLayerCutCap .L .L (params k .layer).g (params k .layer).B p
  common : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 → P3 ≤ p → p < P4 →
    ∀ c, CommonPrimeEstimate p (decide (2^48 ≤ p)) c
  highRoot : RootAnchorsA
  nonroot : NonrootPrimeEstimates

theorem ReducedBandPrimeInputs.toBandPrimeInputs (h : ReducedBandPrimeInputs) : BandPrimeInputs where
  rows := h.rows
  lowRoot := h.lowRoot
  layer := h.layer
  common := commonPrimeInputs_of_observedLower h.common
  highRoot := h.highRoot
  nonroot := nonrootAnchors_iff.mpr h.nonroot

end Sarkozy.RecordInduction.UpperPrime

namespace Sarkozy.RecordInduction.Selected

/-- Remaining selected physical estimates with observed positive forms supplied
by EL22 and one active nonroot row per prime. The middle rows follow from Weil. -/
structure ReducedOperatorInputs : Prop where
  middleFoldPrime : ∀ i, VerifiedFold.PrimeEstimate i
  middleRootPrime : MiddleRoot.PrimeEstimates
  upperBands : UpperPrime.ReducedBandPrimeInputs

theorem ReducedOperatorInputs.toOperatorInputs (h : ReducedOperatorInputs) : SelectedOperatorInputs :=
  ⟨h.middleFoldPrime, h.middleRootPrime, h.upperBands.toBandPrimeInputs⟩

end Sarkozy.RecordInduction.Selected
