module

public import Supplement.SelectedSignedSymmetric
public import Supplement.PhysicalSelectedSignedGrams

/-! The symmetric signed comparison allowance at all 33 physical pieces. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
open Sarkozy.SignedDecomp Sarkozy.PrimeGram Sarkozy.NormBoundsPaper4 Sarkozy.SignedComponents Sarkozy.MainAnchor
  Sarkozy.Envelopes Sarkozy.PaperNumbers Sarkozy.MainFinal2

set_option maxHeartbeats 0 in
theorem symmetricReserve : ∀ k : Fin 33,
    ccolX k+548/100 ≤ value (rows k).foldSym ∧
    (gamX k+eoX k*rX k)*rX k ≤ 1/2000 := by decide +kernel

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
