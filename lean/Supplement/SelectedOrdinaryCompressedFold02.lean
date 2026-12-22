module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 2. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Fold02_0 : groupSum true (0,2)=expected true (0,2) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold02_1 : groupSum true (1,2)=expected true (1,2) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold02_4 : groupSum true (4,2)=expected true (4,2) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold02_5 : groupSum true (5,2)=expected true (5,2) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold02_6 : groupSum true (6,2)=expected true (6,2) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold02_7 : groupSum true (7,2)=expected true (7,2) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Fold02 : ∀i : I,(i,2)∈physical true → groupSum true (i,2)=expected true (i,2) := by
  intro i
  fin_cases i
  · exact fun _=>fee_Fold02_0
  · exact fun _=>fee_Fold02_1
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Fold02_4
  · exact fun _=>fee_Fold02_5
  · exact fun _=>fee_Fold02_6
  · exact fun _=>fee_Fold02_7
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
