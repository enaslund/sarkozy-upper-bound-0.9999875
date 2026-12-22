module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 7. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Fold07_4 : groupSum true (4,7)=expected true (4,7) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold07_5 : groupSum true (5,7)=expected true (5,7) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold07_8 : groupSum true (8,7)=expected true (8,7) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold07_9 : groupSum true (9,7)=expected true (9,7) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold07_10 : groupSum true (10,7)=expected true (10,7) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold07_11 : groupSum true (11,7)=expected true (11,7) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Fold07 : ∀i : I,(i,7)∈physical true → groupSum true (i,7)=expected true (i,7) := by
  intro i
  fin_cases i
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Fold07_4
  · exact fun _=>fee_Fold07_5
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Fold07_8
  · exact fun _=>fee_Fold07_9
  · exact fun _=>fee_Fold07_10
  · exact fun _=>fee_Fold07_11

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
