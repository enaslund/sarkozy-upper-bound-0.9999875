module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 5. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Fold05_0 : groupSum true (0,5)=expected true (0,5) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold05_1 : groupSum true (1,5)=expected true (1,5) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold05_2 : groupSum true (2,5)=expected true (2,5) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold05_3 : groupSum true (3,5)=expected true (3,5) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold05_6 : groupSum true (6,5)=expected true (6,5) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold05_7 : groupSum true (7,5)=expected true (7,5) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Fold05 : ∀i : I,(i,5)∈physical true → groupSum true (i,5)=expected true (i,5) := by
  intro i
  fin_cases i
  · exact fun _=>fee_Fold05_0
  · exact fun _=>fee_Fold05_1
  · exact fun _=>fee_Fold05_2
  · exact fun _=>fee_Fold05_3
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Fold05_6
  · exact fun _=>fee_Fold05_7
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
