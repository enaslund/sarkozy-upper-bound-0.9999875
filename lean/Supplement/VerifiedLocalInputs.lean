module

public import Supplement.PhysicalBlocks
public import Supplement.VerifiedLocalLayers
public import Supplement.VerifiedLocalFold

/-! # Local estimates after the numerical and field-pair reductions -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected

open Sarkozy.BlockSpecPaper Sarkozy.BlockRows Sarkozy.PartV Sarkozy.PartVLaws
  Sarkozy.BlockAdapter

/-- The local assumptions for the selected physical laws, with the F21
block gates verified and a single upper F/E estimate per band. -/
structure ReducedLocalInputs : Prop where
  middleRows : ∀ i, MiddleRowCert i
  middleFoldPrime : ∀ i, VerifiedFold.PrimeEstimate i
  middleRoot : ∀ b i, blockSite b = .inl i → ∀ hne, RootBounds b i hne (root i)
  upperBands : UpperScale.DistinctBandInputs

theorem ReducedLocalInputs.toLocalInputs (h : ReducedLocalInputs) : LocalInputs where
  middleRows := h.middleRows
  middleFold i := VerifiedFold.middleFoldCut (h.middleFoldPrime i)
  middleRoot := h.middleRoot
  upperBands := h.upperBands.toBandInputs

end Sarkozy.RecordInduction.Selected
