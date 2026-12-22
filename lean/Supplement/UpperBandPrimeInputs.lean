module

public import Supplement.UpperBandPrimeGates
public import Supplement.VerifiedLocalInputs

/-! Transfer the prime spectral estimates into all selected upper-band cuts.
The four full field pairs and two observed projections share the two
Route A parameter sets. The choice is determined by whether the prime
`p` lies below `2^48`. -/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime

open Sarkozy.PartV Sarkozy.BlockRows Sarkozy.BlockAdapter Sarkozy.BlockInputs Sarkozy.UpperCapsPaper
  Sarkozy.RecordInduction.UpperScale Sarkozy.FiveType Sarkozy.FiveType.TwoCoord

def CommonPrime (p : ℕ) [Fact p.Prime] (a : Params) : CommonCut → Prop
  | .fl => UpLayerCutCap .F .L a.g a.B p
  | .ff => UpLayerCutCap .F .F a.g a.B p
  | .el => UpLayerCutCap .E .L a.g a.B p
  | .fe => UpLayerCutCap .F .E a.g a.B p
  | .obsG => ObsCutCap .E .L obsRL a.g a.B p
  | .obsC => ObsCutCap .E .L obsCL a.g a.B p

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
/-- The ordinary LL20 cap tested by the inflation theorem equals the
printed refined cap on every low band, including the reserved-law maximum. -/
theorem low_root_cap : ∀ k : Fin 310, k.val < 301 → cap k .root = (row k).root := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
/-- The LL20 positive envelopes agree exactly with the independent chamber
table, and the refined lower coefficient uses the recorded ratio `d/g`. -/
theorem low_root_parameters : ∀ k : Fin 310, k.val < 301 →
    (params k .root).B = (capRow k .LL20).B ∧
    (params k .root).g * capD k .LL20 = (capRow k .LL20).g * (row k).root := by
  decide +kernel

/-- The prime estimates for the two root cuts and the six common cuts.
The latter have two sets of constants on the entire range `[P3,P4)`. -/
structure BandPrimeInputs : Prop where
  rows : ∀ k, UpperRowCert k
  lowRoot : ∀ (k : Fin 310), k.val < 301 → ∀ (p : ℕ) [Fact p.Prime],
    p % 4 = 3 → (bandOf k).1 ≤ p → p < (bandOf k).2 →
      ChamberCutCap .L (ZMod 2) (params k .root).g (params k .root).B p
  layer : ∀ (k : Fin 310) (p : ℕ) [Fact p.Prime],
    p % 4 = 3 → (bandOf k).1 ≤ p → p < (bandOf k).2 →
      UpLayerCutCap .L .L (params k .layer).g (params k .layer).B p
  common : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 → P3 ≤ p → p < P4 → ∀ c,
    CommonPrime p (commonParams (decide (2^48 ≤ p)) c) c
  highRoot : RootAnchorsA
  nonroot : NonrootAnchors

private theorem bandRange : ∀ k : Fin 310, P3 ≤ (bandOf k).1 ∧ (bandOf k).2 ≤ P4 ∧
    ((bandOf k).1 < 2^48 → (bandOf k).2 ≤ 2^48) := by decide +kernel

theorem common_at_band (A : BandPrimeInputs) (k : Fin 310) (c : CommonCut) (p : ℕ) [Fact p.Prime]
    (hp : p % 4 = 3) (hx : (bandOf k).1 ≤ p) (hy : p < (bandOf k).2) :
    CommonPrime p (params k (.common c)) c := by
  obtain ⟨lo,hi,cut⟩ := bandRange k
  have hside : (2^48 ≤ (bandOf k).1) ↔ (2^48 ≤ p) := by
    constructor
    · exact fun h => h.trans hx
    · intro h
      by_contra! hn
      exact (not_lt_of_ge h) (hy.trans_le (cut hn))
  simpa only [params, propext hside] using A.common p hp (lo.trans hx) (hy.trans_le hi) c

def commonBand (k : Fin 310) (c : CommonCut) : Prop :=
  let d : ℝ := cap k (.common c)
  match c with
  | .fl => UpperBandLayerCap k .F .L d
  | .ff => UpperBandLayerCap k .F .F d
  | .el => UpperBandLayerCap k .E .L d
  | .fe => UpperBandLayerCap k .F .E d
  | .obsG => UpperBandObsCap k .E .L obsRL d
  | .obsC => UpperBandObsCap k .E .L obsCL d

theorem toCommonBand (A : BandPrimeInputs) (k : Fin 310) (c : CommonCut) : commonBand k c := by
  obtain ⟨hg,hB,hX,hsq,hd⟩ := inflation k (.common c)
  have hprime := common_at_band A k c
  cases c <;> exact ⟨_, _, _, hg, hB, hX, le_rfl, hsq, hd, hprime⟩

theorem BandPrimeInputs.toDistinct (A : BandPrimeInputs) : DistinctBandInputs where
  rows := A.rows
  observed k := by
    simpa only [UpperObservedCertsP, commonBand, cap, sides, Rat.cast_min, UpperRecords.bandCap,
      UpperRecords.CompletionRecord.realCap, base] using
        And.intro (toCommonBand A k .obsG) (toCommonBand A k .obsC)
  layerLL k := by
    obtain ⟨hg,hB,hX,hsq,hd⟩ := inflation k .layer
    exact ⟨_, _, _, hg, hB, hX, le_rfl, hsq, hd, A.layer k⟩
  layersOther k := by
    simpa only [commonBand, cap, sides, Rat.cast_min, CanonCert, PType.field,
      UpperRecords.bandCap, UpperRecords.CompletionRecord.realCap, base] using
        And.intro (toCommonBand A k .fl) (And.intro (toCommonBand A k .ff)
          (And.intro (toCommonBand A k .el) (toCommonBand A k .fe)))
  lowRoot k hk := by
    obtain ⟨hg,hB,hX,hsq,hd⟩ := inflation k .root
    rw [cap, ite_eq_left hk] at hd
    exact ⟨_, _, _, hg, hB, hX, le_rfl, hsq, hd, A.lowRoot k hk⟩
  highRoot := A.highRoot
  nonroot := A.nonroot

end Sarkozy.RecordInduction.UpperPrime

namespace Sarkozy.RecordInduction.Selected

open Sarkozy.BlockSpecPaper Sarkozy.BlockRows Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockAdapter

structure PrimeLocalInputs : Prop where
  middleRows : ∀ i, MiddleRowCert i
  middleFoldPrime : ∀ i, VerifiedFold.PrimeEstimate i
  middleRoot : ∀ b i, blockSite b = .inl i → ∀ hne, RootBounds b i hne (root i)
  upperBands : UpperPrime.BandPrimeInputs

theorem PrimeLocalInputs.toReducedLocalInputs (A : PrimeLocalInputs) : ReducedLocalInputs :=
  ⟨A.middleRows, A.middleFoldPrime, A.middleRoot, A.upperBands.toDistinct⟩

end Sarkozy.RecordInduction.Selected
