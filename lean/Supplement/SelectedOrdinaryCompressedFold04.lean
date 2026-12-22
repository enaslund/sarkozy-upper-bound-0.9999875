module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 4. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Fold04_0 : groupSum true (0,4)=expected true (0,4) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold04_1 : groupSum true (1,4)=expected true (1,4) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold04_2 : groupSum true (2,4)=expected true (2,4) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold04_3 : groupSum true (3,4)=expected true (3,4) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold04_6 : groupSum true (6,4)=expected true (6,4) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold04_7 : groupSum true (7,4)=expected true (7,4) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Fold04 : ∀i : I,(i,4)∈physical true → groupSum true (i,4)=expected true (i,4) := by
  intro i
  fin_cases i
  · exact fun _=>fee_Fold04_0
  · exact fun _=>fee_Fold04_1
  · exact fun _=>fee_Fold04_2
  · exact fun _=>fee_Fold04_3
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Fold04_6
  · exact fun _=>fee_Fold04_7
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
