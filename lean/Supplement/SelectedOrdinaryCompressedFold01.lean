module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 1. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Fold01_2 : groupSum true (2,1)=expected true (2,1) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold01_3 : groupSum true (3,1)=expected true (3,1) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold01_8 : groupSum true (8,1)=expected true (8,1) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold01_9 : groupSum true (9,1)=expected true (9,1) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold01_10 : groupSum true (10,1)=expected true (10,1) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold01_11 : groupSum true (11,1)=expected true (11,1) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Fold01 : ∀i : I,(i,1)∈physical true → groupSum true (i,1)=expected true (i,1) := by
  intro i
  fin_cases i
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Fold01_2
  · exact fun _=>fee_Fold01_3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Fold01_8
  · exact fun _=>fee_Fold01_9
  · exact fun _=>fee_Fold01_10
  · exact fun _=>fee_Fold01_11

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
