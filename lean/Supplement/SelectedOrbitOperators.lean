module

public import Supplement.HighRootActive
public import Supplement.FoldTranslationCap

/-! Selected prime operators after discharging the invariant F21 sector
and choosing the strongest eligible high LL20 price at each prime. -/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime

open Sarkozy.PartV Sarkozy.UpperCapsPaper Sarkozy.BlockAdapter Sarkozy.BlockRows Sarkozy.BlockInputs

/-- The upper physical prime inputs with a single active high LL20 row. -/
structure ActiveBandPrimeInputs : Prop where
  rows : ∀ k, UpperRowCert k
  lowRoot : ∀ (k : Fin 310), k.val < 301 → ∀ (p : ℕ) [Fact p.Prime],
    p % 4 = 3 → (bandOf k).1 ≤ p → p < (bandOf k).2 →
      ChamberCutCap .L (ZMod 2) (params k .root).g (params k .root).B p
  layer : ∀ (k : Fin 310) (p : ℕ) [Fact p.Prime],
    p % 4 = 3 → (bandOf k).1 ≤ p → p < (bandOf k).2 →
      UpLayerCutCap .L .L (params k .layer).g (params k .layer).B p
  common : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 → P3 ≤ p → p < P4 →
    ∀ c, CommonPrimeEstimate p (decide (2^48 ≤ p)) c
  highRoot : HighRootPrimeEstimates
  nonroot : NonrootPrimeEstimates

theorem ActiveBandPrimeInputs.toReduced (h : ActiveBandPrimeInputs) : ReducedBandPrimeInputs :=
  ⟨h.rows, h.lowRoot, h.layer, h.common, highRootAnchors_iff.mpr h.highRoot, h.nonroot⟩

end Sarkozy.RecordInduction.UpperPrime

namespace Sarkozy.RecordInduction.Selected

/-- The remaining selected prime estimates, with F21 tested only on the
complement of the translation-invariant functions. -/
structure OrbitOperatorInputs : Prop where
  middleFoldPrime : ∀ i, VerifiedFold.NonInvariantPrimeEstimate i
  middleRootPrime : MiddleRoot.PrimeEstimates
  upperBands : UpperPrime.ActiveBandPrimeInputs

theorem OrbitOperatorInputs.toReducedOperatorInputs (h : OrbitOperatorInputs) :
    ReducedOperatorInputs :=
  ⟨fun i => VerifiedFold.primeEstimate_of_nonInvariant (h.middleFoldPrime i),
    h.middleRootPrime, h.upperBands.toReduced⟩

end Sarkozy.RecordInduction.Selected
