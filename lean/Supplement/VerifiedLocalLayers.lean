module

public import Supplement.UpperScaleAnalytic

/-! # The shared F/E layer certificate on the 310 upper bands

The states DS, DR and DC have the same two fields. The source records
give them the same cap in both orientations. Thus one F/E estimate
suffices on each band.
-/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperScale

open Sarkozy.PartV Sarkozy.FiveType Sarkozy.FiveType.TwoCoord Sarkozy.BlockRows
  Sarkozy.BlockInputs Sarkozy.BlockAdapter Sarkozy.UpperCapsPaper

private theorem feCaps : ∀ i : Fin 310,
    let c := (UpperRecords.CompletionData.record i).cap
    (c .D .R = c .D .S ∧ c .R .D = c .S .D) ∧
    (c .D .C = c .D .S ∧ c .C .D = c .S .D) := by
  decide +kernel

/-- One canonical estimate for each of the four unchanged field pairs
FL, FF, EL and FE. -/
structure DistinctBandInputs : Prop where
  rows : ∀ k, UpperRowCert k
  observed : ∀ k, UpperObservedCertsP k
  layerLL : ∀ k, UpperBandLayerCap k .L .L (selectedLayer k)
  layersOther : ∀ k, CanonCert k .D .L ∧ CanonCert k .D .D ∧
    CanonCert k .S .L ∧ CanonCert k .D .S
  lowRoot : ∀ k : Fin 310, k.val < 301 → UpperBandRootCap k .L (ZMod 2) (rootCap k)
  highRoot : RootAnchorsA
  nonroot : NonrootAnchors

theorem DistinctBandInputs.toBandInputs (h : DistinctBandInputs) : BandInputs where
  rows := h.rows
  observed := h.observed
  layerLL := h.layerLL
  layersOther k := by
    obtain ⟨hDL, hDD, hSL, hDS⟩ := h.layersOther k
    obtain ⟨⟨hr, hr'⟩, hc, hc'⟩ := feCaps k
    refine ⟨hDL, hDD, hSL, hDS, ?_, ?_⟩
    · simpa only [CanonCert, UpperRecords.bandCap, UpperRecords.CompletionRecord.realCap,
        PType.field, hr, hr'] using hDS
    · simpa only [CanonCert, UpperRecords.bandCap, UpperRecords.CompletionRecord.realCap,
        PType.field, hc, hc'] using hDS
  lowRoot := h.lowRoot
  highRoot := h.highRoot
  nonroot := h.nonroot

end Sarkozy.RecordInduction.UpperScale
