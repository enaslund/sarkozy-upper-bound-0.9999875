module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 6. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Fold06_4 : groupSum true (4,6)=expected true (4,6) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold06_5 : groupSum true (5,6)=expected true (5,6) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold06_8 : groupSum true (8,6)=expected true (8,6) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold06_9 : groupSum true (9,6)=expected true (9,6) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold06_10 : groupSum true (10,6)=expected true (10,6) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold06_11 : groupSum true (11,6)=expected true (11,6) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Fold06 : ∀i : I,(i,6)∈physical true → groupSum true (i,6)=expected true (i,6) := by
  intro i
  fin_cases i
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Fold06_4
  · exact fun _=>fee_Fold06_5
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Fold06_8
  · exact fun _=>fee_Fold06_9
  · exact fun _=>fee_Fold06_10
  · exact fun _=>fee_Fold06_11

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
