module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 8. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Fold08_4 : groupSum true (4,8)=expected true (4,8) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold08_5 : groupSum true (5,8)=expected true (5,8) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold08_6 : groupSum true (6,8)=expected true (6,8) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold08_7 : groupSum true (7,8)=expected true (7,8) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold08_10 : groupSum true (10,8)=expected true (10,8) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold08_11 : groupSum true (11,8)=expected true (11,8) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Fold08 : ∀i : I,(i,8)∈physical true → groupSum true (i,8)=expected true (i,8) := by
  intro i
  fin_cases i
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Fold08_4
  · exact fun _=>fee_Fold08_5
  · exact fun _=>fee_Fold08_6
  · exact fun _=>fee_Fold08_7
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Fold08_10
  · exact fun _=>fee_Fold08_11

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
