module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 9. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Fold09_4 : groupSum true (4,9)=expected true (4,9) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold09_5 : groupSum true (5,9)=expected true (5,9) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold09_6 : groupSum true (6,9)=expected true (6,9) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold09_7 : groupSum true (7,9)=expected true (7,9) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold09_10 : groupSum true (10,9)=expected true (10,9) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold09_11 : groupSum true (11,9)=expected true (11,9) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Fold09 : ∀i : I,(i,9)∈physical true → groupSum true (i,9)=expected true (i,9) := by
  intro i
  fin_cases i
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Fold09_4
  · exact fun _=>fee_Fold09_5
  · exact fun _=>fee_Fold09_6
  · exact fun _=>fee_Fold09_7
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Fold09_10
  · exact fun _=>fee_Fold09_11

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
