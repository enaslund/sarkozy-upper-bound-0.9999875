module

public import Supplement.MiddleFoldInfluence
public import Supplement.MiddleRootPrimeInputs

/-! All matching, folded marginal-density and folded correlation estimates
for the selected middle rows follow from the standing Weil assumption. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected

theorem twoLayerFold_of_weil (w : Target.Weil) (i : Fin 33) : MiddleRow.TwoLayerFoldCorrelations i :=
  fun _ _ h3 hp _ => MiddleRow.FoldInfluence.physical_correlation w i h3 hp

/-- Both selected middle-row certificates, on the matching and folded physical
laws of the one- and two-layer graphs, under the standing Weil estimate. -/
theorem middleRowCert_of_weil (w : Target.Weil) (i : Fin 33) : BlockRows.MiddleRowCert i :=
  MiddleRow.primeRows_to_middle (twoLayerFold_of_weil w i).toFoldPrimeRows.toRemainingPrimeRows.toPrimeRows

structure SelectedOperatorInputs : Prop where
  middleFoldPrime : ∀ i, VerifiedFold.PrimeEstimate i
  middleRootPrime : MiddleRoot.PrimeEstimates
  upperBands : UpperPrime.BandPrimeInputs

theorem SelectedOperatorInputs.withRows (h : SelectedOperatorInputs) (w : Target.Weil) : SelectedPrimeInputs where
  middleTwoLayerFold := twoLayerFold_of_weil w
  middleFoldPrime := h.middleFoldPrime
  middleRootPrime := h.middleRootPrime
  upperBands := h.upperBands

end Sarkozy.RecordInduction.Selected
