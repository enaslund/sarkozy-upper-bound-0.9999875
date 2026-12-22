module

public import Supplement.FarBandAssembly
public import Supplement.FarBandDataBudget
public import Supplement.FarBandFastPrices
public import Supplement.FarBandRows
public import Supplement.LowBandCharges

/-! The five published charge ceilings on each of the nine far bands, combined
with the kernel replay for the 301 low bands. -/

@[expose] public section

namespace Sarkozy.RecordInduction.ChargeIntervals

open Sarkozy.HsumProof Sarkozy.NumericalFields Sarkozy.UpperComparison Fixed

/- Independent direct signed-interval replay of the complete first far band. -/
set_option maxRecDepth 500000 in
set_option maxHeartbeats 20000000 in
private theorem first_signed : FarRows0.rows.all (farPriceOK 52) = true := by decide +kernel

theorem far_enclosures : FarEnclosures := by
  intro k hk d hd
  obtain ⟨f, rfl⟩ : ∃ f : Fin 9, k = farKey f :=
    ⟨farIdx k, Fin.ext (by simp only [farKey, farIdx]; omega)⟩
  fin_cases f
  · exact far_band_enclosure hk FarRows0.rows FarRows0.layout 
      (fun _ hp => boundedPiece_of_signed (List.all_eq_true.mp first_signed _ hp)) hd
  · exact far_band_enclosure hk FarRows1.rows FarRows1.layout 
      (fun _ hp => boundedPiece_of_fast (List.all_eq_true.mp FarRows1.checked _ hp)) hd
  · exact far_band_enclosure hk FarRows2.rows FarRows2.layout 
      (fun _ hp => boundedPiece_of_fast (List.all_eq_true.mp FarRows2.checked _ hp)) hd
  · exact far_band_enclosure hk FarRows3.rows FarRows3.layout 
      (fun _ hp => boundedPiece_of_fast (List.all_eq_true.mp FarRows3.checked _ hp)) hd
  · exact far_band_enclosure hk FarRows4.rows FarRows4.layout 
      (fun _ hp => boundedPiece_of_fast (List.all_eq_true.mp FarRows4.checked _ hp)) hd
  · exact far_band_enclosure hk FarRows5.rows FarRows5.layout 
      (fun _ hp => boundedPiece_of_fast (List.all_eq_true.mp FarRows5.checked _ hp)) hd
  · exact far_band_enclosure hk FarRows6.rows FarRows6.layout 
      (fun _ hp => boundedPiece_of_fast (List.all_eq_true.mp FarRows6.checked _ hp)) hd
  · exact far_band_enclosure hk FarRows7.rows FarRows7.layout 
      (fun _ hp => boundedPiece_of_fast (List.all_eq_true.mp FarRows7.checked _ hp)) hd
  · exact far_band_enclosure hk FarRows8.rows FarRows8.layout 
      (fun _ hp => boundedPiece_of_fast (List.all_eq_true.mp FarRows8.checked _ hp)) hd

/-- All 1,550 charge inequalities at the published decay exponent. -/
theorem verified_enclosures : Selected.CellEnclosures := all_enclosures far_enclosures

end Sarkozy.RecordInduction.ChargeIntervals
