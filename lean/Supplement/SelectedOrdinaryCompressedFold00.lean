module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 0. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Fold00_2 : groupSum true (2,0)=expected true (2,0) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold00_3 : groupSum true (3,0)=expected true (3,0) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold00_8 : groupSum true (8,0)=expected true (8,0) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold00_9 : groupSum true (9,0)=expected true (9,0) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold00_10 : groupSum true (10,0)=expected true (10,0) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold00_11 : groupSum true (11,0)=expected true (11,0) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Fold00 : ∀i : I,(i,0)∈physical true → groupSum true (i,0)=expected true (i,0) := by
  intro i
  fin_cases i
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Fold00_2
  · exact fun _=>fee_Fold00_3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Fold00_8
  · exact fun _=>fee_Fold00_9
  · exact fun _=>fee_Fold00_10
  · exact fun _=>fee_Fold00_11

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
